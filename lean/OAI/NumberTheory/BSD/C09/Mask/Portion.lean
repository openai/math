module
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.List.Pairwise

/-!
# Half-open portions of the mask tape
-/

open scoped NNReal

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD

/-- A portion, viewed as a half-open interval. -/
@[ext]
structure Portion where
  start : ℝ≥0
  len : ℝ≥0

namespace Portion

def finish (p : Portion) : ℝ≥0 := p.start + p.len

@[simp] lemma finish_mk (a b : ℝ≥0) : (mk a b).finish = a + b := rfl

lemma start_le_finish (p : Portion) : p.start ≤ p.finish :=
  le_self_add

/-- Apart; zero-length portions should also be ordered with the other portions. -/
def Apart (p q : Portion) : Prop :=
  p.finish ≤ q.start ∨ q.finish ≤ p.start

/-- Interval containment. -/
def Inside (p q : Portion) : Prop :=
  q.start ≤ p.start ∧ p.finish ≤ q.finish

def front (t : ℝ≥0) : Portion := ⟨0, t⟩

@[simp] lemma start_front (t : ℝ≥0) : (front t).start = 0 := rfl

@[simp] lemma len_front (t : ℝ≥0) : (front t).len = t := rfl

@[simp] lemma finish_front (t : ℝ≥0) : (front t).finish = t := zero_add _

variable {p q r : Portion}

/-- Membership of a nonnegative point. -/
instance : Membership ℝ≥0 Portion where
  mem p t := p.start ≤ t ∧ t < p.finish

lemma mem_iff {t : ℝ≥0} : t ∈ p ↔ p.start ≤ t ∧ t < p.finish := .rfl

instance (t : ℝ≥0) (p : Portion) : Decidable (t ∈ p) :=
  decidable_of_iff' _ mem_iff

lemma Inside.refl (p : Portion) : p.Inside p := ⟨le_rfl, le_rfl⟩

lemma Inside.trans (h : p.Inside q) (h' : q.Inside r) : p.Inside r :=
  ⟨h'.1.trans h.1, h.2.trans h'.2⟩

lemma Inside.len_le (h : p.Inside q) : p.len ≤ q.len := by
  exact le_of_add_le_add_left (a := q.start)
    ((add_le_add_left h.1 _).trans h.2)

lemma Inside.mem (h : p.Inside q) {t : ℝ≥0} (ht : t ∈ p) : t ∈ q :=
  ⟨h.1.trans ht.1, ht.2.trans_le h.2⟩

lemma Apart.symm (h : p.Apart q) : q.Apart p :=
  Or.symm h

lemma Apart.mono_left (h : p.Apart q) (hr : r.Inside p) : r.Apart q :=
  h.imp (hr.2.trans ·) (·.trans hr.1)

lemma Apart.mono_right (h : p.Apart q) (hr : r.Inside q) : p.Apart r :=
  (h.symm.mono_left hr).symm

lemma Apart.not_mem (h : p.Apart q) {t : ℝ≥0} (ht : t ∈ p) : t ∉ q :=
  fun hq => h.elim (ht.2.not_ge <| ·.trans hq.1) (hq.2.not_ge <| ·.trans ht.1)

lemma apart_of_le (h : p.finish ≤ q.start) : p.Apart q := Or.inl h

lemma inside_mk {a b c : ℝ≥0} (h : b ≤ c) : (mk a b).Inside (mk a c) :=
  ⟨le_rfl, add_le_add_right h _⟩

lemma inside_front {a b : ℝ≥0} (h : a ≤ b) : (front a).Inside (front b) :=
  inside_mk h

lemma mem_add {a b c t : ℝ≥0} :
    t ∈ mk a (b+c) ↔ t ∈ mk a b ∨ t ∈ mk (a+b) c := by
  simp only [mem_iff, finish_mk, ← add_assoc]
  constructor
  · rintro ⟨ha, hc⟩
    rcases lt_or_ge t (a+b) with hb|hb
    · exact .inl ⟨ha, hb⟩
    · exact .inr ⟨hb, hc⟩
  · rintro (⟨ha,hb⟩|⟨hb,hc⟩)
    · exact ⟨ha, hb.trans_le le_self_add⟩
    · exact ⟨le_self_add.trans hb, hc⟩

lemma exists_apart_after {ι : Type*} [Finite ι] (a : ℝ≥0) (b : ι → ℝ≥0) :
    ∃ p : ι → Portion, (∀ i, (p i).len = b i) ∧
      (Pairwise fun i j => (p i).Apart (p j)) ∧ (∀ i, a ≤ (p i).start) := by
  induction ι using Finite.induction_empty_option generalizing a with
  | of_equiv e ih =>
    obtain ⟨p, hp, h, ha⟩ := ih a (fun i => b (e i))
    refine ⟨fun i => p (e.symm i), fun i => ?_, fun i j ne => h (e.symm.injective.ne ne),
      fun i => ha _⟩
    rw [hp, e.apply_symm_apply]
  | h_empty =>
    exact ⟨PEmpty.elim, fun i => PEmpty.elim i, fun i => PEmpty.elim i, fun i => PEmpty.elim i⟩
  | h_option ih =>
    obtain ⟨p, hp, h, ha⟩ := ih (a + b none) (fun i => b (some i))
    refine ⟨fun i => i.elim ⟨a, b none⟩ p, ?_, ?_, ?_⟩
    · rintro (_|i)
      · rfl
      · exact hp i
    · rintro (_|i) (_|j) hij
      · exact (hij rfl).elim
      · exact Or.inl (ha j)
      · exact Or.inr (ha i)
      · exact h (hij ∘ congrArg some)
    · rintro (_|i)
      · exact le_rfl
      · exact le_self_add.trans (ha i)

lemma exists_apart {ι : Type*} [Finite ι] (b : ι → ℝ≥0) :
    ∃ p : ι → Portion, (∀ i, (p i).len = b i) ∧ (Pairwise fun i j => (p i).Apart (p j)) := by
  obtain ⟨p, hp, h, -⟩ := exists_apart_after 0 b
  exact ⟨p, hp, h⟩

end Portion

/-- A list of targets with assigned portions. -/
abbrev Tags (α : Type*) := List (Portion × α)

namespace Tags

variable {α β γ : Type*}

def Apart (P : Tags α) : Prop :=
  P.Pairwise fun x y => x.1.Apart y.1

@[simp] lemma apart_nil : Apart ([] : Tags α) := List.Pairwise.nil

lemma apart_cons (p : Portion × α) (P : Tags α) :
    Apart (p::P) ↔ (∀ q ∈ P, p.1.Apart q.1) ∧ P.Apart :=
  List.pairwise_cons

lemma apart_append (P Q : Tags α) :
    Apart (P++Q) ↔ P.Apart ∧ Q.Apart ∧ ∀ p ∈ P, ∀ q ∈ Q, p.1.Apart q.1 :=
  List.pairwise_append

def on (P : Tags α) (f : α → β) : Tags β :=
  P.map fun x => (x.1, f x.2)

@[simp] lemma on_nil (f : α → β) : on [] f = [] := rfl

@[simp] lemma on_cons (p : Portion × α) (P : Tags α) (f : α → β) :
    on (p::P) f = (p.1, f p.2) :: on P f := rfl

lemma on_append (P Q : Tags α) (f : α → β) : on (P++Q) f = on P f ++ on Q f :=
  List.map_append

lemma mem_on (P : Tags α) (f : α → β) (q : Portion × β) :
    q ∈ P.on f ↔ ∃ p ∈ P, (p.1, f p.2) = q :=
  List.mem_map

lemma on_on (P : Tags α) (f : α → β) (g : β → γ) :
    (P.on f).on g = P.on (fun x => g (f x)) :=
  List.map_map

@[simp] lemma apart_on (P : Tags α) (f : α → β) : (P.on f).Apart ↔ P.Apart :=
  List.pairwise_map

lemma Apart.on {P : Tags α} (h : P.Apart) (f : α → β) : (P.on f).Apart :=
  (apart_on ..).2 h

/-- Penalty list with portion lengths as weights. -/
def pen (P : Tags α) : List (ℝ≥0 × α) :=
  P.map fun x => (x.1.len, x.2)

@[simp] lemma pen_nil : pen ([] : Tags α) = [] := rfl

@[simp] lemma pen_cons (p : Portion × α) (P : Tags α) :
    pen (p::P) = (p.1.len, p.2) :: pen P := rfl

lemma pen_append (P Q : Tags α) : pen (P++Q) = pen P ++ pen Q :=
  List.map_append

lemma pen_on (P : Tags α) (f : α → β) :
    (P.on f).pen = P.pen.map (fun x => (x.1, f x.2)) := by
  simp [pen, on, Function.comp_def]

/-- Allocate portions sequentially starting at `a`. -/
def chain (a : ℝ≥0) (l : List (ℝ≥0 × α)) : Tags α :=
  match l with
  | [] => []
  | p::ps => (⟨a, p.1⟩, p.2) :: chain (a+p.1) ps

@[simp] lemma chain_nil (a : ℝ≥0) : chain a ([] : List (ℝ≥0 × α)) = [] := rfl

@[simp] lemma chain_cons (a : ℝ≥0) (p : ℝ≥0 × α) (l : List (ℝ≥0 × α)) :
    chain a (p::l) = (⟨a, p.1⟩, p.2) :: chain (a+p.1) l := rfl

@[simp] lemma pen_chain (a : ℝ≥0) (l : List (ℝ≥0 × α)) : (chain a l).pen = l := by
  induction l generalizing a with
  | nil => rfl
  | cons p ps ih => simp [ih]

lemma on_chain (a : ℝ≥0) (l : List (ℝ≥0 × α)) (f : α → β) :
    (chain a l).on f = chain a (l.map fun x => (x.1, f x.2)) := by
  induction l generalizing a with
  | nil => rfl
  | cons p ps ih => simp [ih]

lemma le_start_of_mem_chain {a : ℝ≥0} {l : List (ℝ≥0 × α)} {p : Portion × α}
    (hp : p ∈ chain a l) : a ≤ p.1.start := by
  induction l generalizing a with
  | nil => simp at hp
  | cons q qs ih =>
    rw [chain_cons, List.mem_cons] at hp
    rcases hp with rfl|hp
    · exact le_rfl
    · exact le_self_add.trans (ih hp)

@[simp] lemma apart_chain (a : ℝ≥0) (l : List (ℝ≥0 × α)) : (chain a l).Apart := by
  induction l generalizing a with
  | nil => exact apart_nil
  | cons p ps ih =>
    rw [chain_cons, apart_cons]
    exact ⟨fun _ h => Portion.apart_of_le (le_start_of_mem_chain h), ih _⟩

end Tags

end OAI.NumberTheory.BSD
