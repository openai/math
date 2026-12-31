module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Depth
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Bucket

/-!
# Allowable settings and single-state paths

`Seat` is the choice of parameters to use on one row;
a `Stage` specifies these at every packing state, mutually
constrained so strict transport works.

The order allows all monotone enrichments (adding tests,
increasing depths, lowering triggers). `Flood`: triggers
unchanged. `Tie`: only trigger changes, full depth.
We'll study one-state changes of each type. To chain these,
use `Wave`s: changes at all states which can be decomposed
into single changes in order.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello


variable {D : Deck} {toll : ℝ} {A B : Pack D}

@[ext]
structure Seat (D : Deck) (toll : ℝ) where
  d : Dial D
  z : WithTop ℝ
  deep : ↑(D.threshold toll) ≤ z
  base : z ≠ ⊤ → d.Baseline

namespace Seat

structure Advance (a b : Seat D toll) : Prop where
  cap : a.d.cap ≤ b.d.cap
  budget : a.d.budget ≤ b.d.budget
  low : b.d.low ≤ a.d.low
  trig : b.d.trig ≤ a.d.trig
  z : a.z ≤ b.z

instance : Preorder (Seat D toll) where
  le := Advance
  le_refl _ := ⟨le_rfl,le_rfl,le_rfl,le_rfl,le_rfl⟩
  le_trans _ _ _ h h' :=
    ⟨h.cap.trans h'.cap,h.budget.trans h'.budget,
      h'.low.trans h.low,h'.trig.trans h.trig,h.z.trans h'.z⟩

variable {a b : Seat D toll} {J : Finset ℕ} {q : Query A J}

lemma more_x (h : a ≤ b) (hq : a.d.X q) : b.d.X q :=
  ⟨hq.pack,hq.root.trans (h.cap _),
    fun i hi x hx => ⟨(hq.leaves i hi x hx).1.weaken h.low,
      (hq.leaves i hi x hx).2.trans (h.cap i)⟩, hq.fee.trans h.budget⟩

lemma more_trigger (h : a ≤ b) (hq : a.d.Trigger B q) : b.d.Trigger B q :=
  ⟨hq.1,fun t ht => (hq.2 t ht).weaken h.trig⟩

lemma more_slice (h : a ≤ b) (hq : a.d.Slice B q) : b.d.Slice B q :=
  ⟨more_x h hq.1, more_trigger h hq.2⟩

lemma more_y (h : a ≤ b) (hq : a.d.Y q) : b.d.Y q :=
  ⟨_,more_slice h hq.choose_spec⟩

lemma more (h : a ≤ b) {o : Bool} (hq : a.d.Wanted o q) : b.d.Wanted o q := by
  cases o
  · exact more_x h hq
  · exact more_y h hq

def Flood (a b : Seat D toll) : Prop :=
  a ≤ b ∧ a.d.trig = b.d.trig

lemma Flood.y (f : Flood a b) (hq : b.d.Y q) (hx : a.d.X q) : a.d.Y q := by
  obtain ⟨B,_,lt,h⟩ := hq
  exact ⟨B,hx,lt,fun t ht => by rw [f.2]; exact h t ht⟩

structure Tie (a b : Seat D toll) : Prop where
  le : a ≤ b
  full : a.z = ⊤
  same {A : Pack D} {J : Finset ℕ} (q : Query A J) : b.d.X q ↔ a.d.X q

/-- Pairwise conditions. -/
structure Link (A B : Pack D) (a b : Seat D toll) : Prop where
  cap : ∀ i, a.d.cap i ≤ b.d.cap i + D.η
  budget : a.d.budget ≤ b.d.budget + D.η
  low : b.d.low + D.η ≤ a.d.trig
  trig : B.q < A.q → b.d.trig + D.η ≤ a.d.trig
  z : a.z ≤ b.z + 1

/-- No flexible vertices; used on the path to the limits. -/
def Fixed (a : Seat D toll) : Prop := a.d.flex.card = 0

/-- At the threshold depth and with at most three flexible vertices; used in deletion. -/
def Counting (a : Seat D toll) : Prop :=
  a.z = ↑(D.threshold toll) ∧ a.d.flex.card ≤ 3

lemma Counting.finite (h : a.Counting) : a.z ≠ ⊤ := by rw [h.1]; simp

end Seat

@[ext]
structure Stage (D : Deck) (toll : ℝ) where
  seat : Pack D → Seat D toll
  link : ∀ A B, Seat.Link A B (seat A) (seat B)

namespace Stage

instance : Preorder (Stage D toll) := Preorder.lift seat

variable {S T : Stage D toll}

lemma mono (h : S ≤ T) (A : Pack D) : S.seat A ≤ T.seat A := h A

def Full (S : Stage D toll) := ∀ A, (S.seat A).z = ⊤

lemma full_of (hz : (S.seat A).z = ⊤) : S.Full := by
  intro B
  have h := (S.link A B).z
  rw [hz] at h
  simpa using h

lemma Full.mono (f : S.Full) (h : S ≤ T) : T.Full :=
  fun A => top_unique ((f A).symm.le.trans (Stage.mono h A).z)

def Fixed (S : Stage D toll) := ∀ A, (S.seat A).Fixed
def Counting (S : Stage D toll) := ∀ A, (S.seat A).Counting

/-- One-state change (with the weak order alone). -/
structure One (S T : Stage D toll) (A : Pack D) : Prop where
  le : S ≤ T
  rest : ∀ B, B ≠ A → S.seat B = T.seat B

/-- A set of changes so local they can be performed one at a time. -/
structure Wave (S T : Stage D toll) : Prop where
  le : S ≤ T
  cap : ∀ A B i, (T.seat A).d.cap i ≤ (S.seat B).d.cap i + D.η
  budget : ∀ A B, (T.seat A).d.budget ≤ (S.seat B).d.budget + D.η
  low : ∀ A B, (S.seat B).d.low + D.η ≤ (T.seat A).d.trig
  z : ∀ A B, (T.seat A).z ≤ (S.seat B).z + 1

/-- A path through stages satisfying P, by single-seat changes of kind r. -/
inductive Route (P : Stage D toll → Prop)
    (r : Seat D toll → Seat D toll → Prop) (S : Stage D toll) :
    Stage D toll → ℕ → Prop where
  | nil : P S → Route P r S S 0
  | step {U T A k} : Route P r S U k → P T → One U T A →
      r (U.seat A) (T.seat A) → Route P r S T (k+1)

namespace Route

variable {P : Stage D toll → Prop} {r : Seat D toll → Seat D toll → Prop} {k : ℕ}

lemma last (h : Route P r S T k) : P T := by cases h <;> assumption

lemma le (h : Route P r S T k) : S ≤ T := by
  induction h with
  | nil => exact le_rfl
  | step _ _ h _ ih => exact ih.trans h.le

lemma trans {U : Stage D toll} {j : ℕ} (h : Route P r S U j) (h' : Route P r U T k) :
    Route P r S T (j+k) := by
  induction h' with
  | nil => exact h
  | step _ ht ho hr ih => exact step ih ht ho hr

end Route

lemma Wave.route (h : Wave S T) (p : Seat D toll → Prop) {r : Seat D toll → Seat D toll → Prop}
    (hs : ∀ A, p (S.seat A)) (ht : ∀ A, p (T.seat A))
    (hr : ∀ A, r (S.seat A) (T.seat A)) :
    Route (fun U => ∀ A, p (U.seat A)) r S T (Fintype.card (Pack D)) := by
  let rank := (Fintype.orderIsoFinOfCardEq (Pack D) rfl).symm
  let R (k : ℕ) : Stage D toll :=
    { seat := fun A => if (rank A).val < k then T.seat A else S.seat A
      link := by
        intro A B
        split <;> split
        · exact T.link A B
        · exact ⟨h.cap A B,h.budget A B,h.low A B,fun hq => by
            have : (rank B).val < (rank A).val := rank.strictMono (Pack.lt_of_q hq)
            omega,
            h.z A B⟩
        · have g := S.link A B
          have b := mono h.le B
          exact ⟨fun i => (g.cap i).trans (add_le_add (b.cap i) le_rfl),
            g.budget.trans (add_le_add b.budget le_rfl),
            (add_le_add b.low le_rfl).trans g.low,
            fun hq => (add_le_add b.trig le_rfl).trans (g.trig hq),
            g.z.trans (add_le_add b.z le_rfl)⟩
        · exact S.link A B }
  have e (k : ℕ) (A : Pack D) : (R k).seat A =
      if (rank A).val < k then T.seat A else S.seat A := rfl
  have f : T = R (Fintype.card (Pack D)) :=
    Stage.ext (funext fun A => by rw [e, ite_eq_left (rank A).isLt])
  rw [f]
  suffices g : ∀ k ≤ Fintype.card (Pack D),
      Route (fun U => ∀ A, p (U.seat A)) r S (R k) k from g _ le_rfl
  intro k hk
  induction k with
  | zero =>
    rw [show R 0 = S from Stage.ext (funext fun A => by simp [e])]
    exact .nil hs
  | succ k ih =>
    let A := rank.symm ⟨k,hk⟩
    have v : (rank A).val = k := congrArg Fin.val (rank.apply_symm_apply _)
    refine .step (A:=A) (ih (Nat.le_of_succ_le hk)) ?_ ⟨?_,?_⟩ ?_
    · intro B
      rw [e]
      split
      · exact ht _
      · exact hs _
    · intro B
      rw [e,e]
      split <;> split
      · exact le_rfl
      · omega
      · exact mono h.le B
      · exact le_rfl
    · intro B ne
      have hv : (rank B).val ≠ k := fun hb =>
        ne (rank.injective (Fin.ext (hb.trans v.symm)))
      rw [e,e]
      split <;> split <;> first | rfl | omega
    · rw [e,e,v,ite_eq_right (lt_irrefl k),ite_eq_left (Nat.lt_succ_self k)]
      exact hr _

end Stage

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello
