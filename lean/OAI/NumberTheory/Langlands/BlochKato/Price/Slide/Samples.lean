module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Ruler
import OAI.NumberTheory.Langlands.BlochKato.Price.Pre.Control

/-!
# Coupons and marked legs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Slide

variable {O K I : Type} [CommRing O] [CommRing K] [Algebra O K] {s : Set I}
  (P : Pre O K s)
variable {α β γ : Type}

def code (α : Type) [Finite α] : α ↪ ℕ :=
  ⟨_, (Countable.exists_injective_nat α).choose_spec⟩

def sticker (i : s) [Finite α] (a : α) : P.V :=
  P.mark (.tag {i.val} (code α a))

/-- Terms of a diagonal wire of a given size. -/
def cable (i j : s) [Finite α] (a : α) : P.V :=
  P.t (sticker P i a) (sticker P j a)

def pin (i : s) [Finite β] (j : α → β) : P.Doc α :=
  P.note (fun a => sticker P i (j a))

def ink (n : α → ℤ) : P.Doc α := P.note (fun a => n a • P.u)

lemma note_ink (n : α → ℤ) (x : α → P.V) :
    P.note (fun a => n a • x a) = ink P n * P.note x := by
  have ht : P.note (fun a => P.t P.u (x a)) = P.note x := by simp
  have h : P.note (fun a => n a • P.t P.u (x a)) = _ :=
    Pre.note_lin ht (v := fun a => n a • x a) (by
      intro _ _ _ _ _ e a
      simp [e])
  rw [ink, ← P.note_t, ← h]
  simp

lemma pin_pair (i : s) [Finite β] [Finite γ] (j : α → β) (k : α → γ) :
    pin P i (fun a => (j a, k a)) = pin P i j * pin P i k := by
  unfold pin sticker
  rw [← P.note_mark_zip]
  apply P.note_mark_eq
  intro r a b
  by_cases h : r.val = i.val <;> simp [h]

lemma pin_copy (i : s) [Finite β] (j : α → β) :
    pin P i j * pin P i j = pin P i j := by
  unfold pin sticker
  rw [← P.note_mark_zip]
  apply P.note_mark_eq
  intro r a b
  simp

lemma ink_le (i : s) [Finite β] (j : α → β) {n : α → ℤ}
    (det : ∀ a b, j a = j b → n a = n b) :
    ink P n ≤ pin P i j := by
  let m (a) : Mark I := .tag {i.val} (code β (j a))
  have h := P.note_label_act i m (fun _ => P.u) (fun a => n a • (P.S i).e) (by
    intro a b e
    simp [m] at e
    rw [det a b e])
  rw [P.note_label _ (fun _ => P.u), P.note_u, mul_one] at h
  change _ ≤ pin P i j at h
  refine le_trans ?_ h
  refine le_trans ?_ (P.note_le_label _ _)
  simp [ink, P.valid.eu]

lemma lives_sticker (i : s) [Finite α] (a : α) {p} (h : i.val ∈ p) :
    P.Lives p (sticker P i a) :=
  P.lives_mark (Mark.on_tag_of_subset (by simpa) _)

lemma sum_bill_le [Fintype α] {x y : α → P.V} (h : P.note x ≤ P.note y) :
    P.bill (∑ a, x a) ≤ P.bill (∑ a, y a) :=
  Pre.bill_lin_le h (by intro _ _ _ _ _ e; simp [e])

lemma sum_bill [Fintype α] {x y : α → P.V} (h : P.note x = P.note y) :
    P.bill (∑ a, x a) = P.bill (∑ a, y a) :=
  le_antisymm (sum_bill_le P h.le) (sum_bill_le P h.ge)

lemma board_move [Fintype α] [Fintype β] (j : α → β) (T : α → P.V) (x y : s) :
    P.bill (∑ a, P.t (sticker P x (j a)) (T a)) ≤
      P.bill (∑ b : β, cable P x y b) *
        P.bill (∑ a, P.t (sticker P y (j a)) (T a)) := by
  classical
  let d (z : α × β) : ℤ := if z.2 = j z.1 then 1 else 0
  have h : P.note (fun z => d z • P.t (sticker P x z.2) (T z.1)) ≤
      P.note (fun z => P.t (cable P x y z.2) (P.t (sticker P y (j z.1)) (T z.1))) := by
    rw [note_ink]
    simp only [cable, P.note_t]
    refine (Pre.Doc.mul_mono (ink_le P y (fun z => (z.2, j z.1)) ?_) le_rfl).trans_eq ?_
    · simp [d]
      grind
    · rw [pin_pair]
      simp only [pin]
      ac_rfl
  rw [← P.bill_t]
  have g := sum_bill_le P h
  simp [d, Fintype.sum_prod_type, ite_smul] at g
  simp
  exact g

lemma cable_note (x y : s) [DecidableEq I] [Finite α] :
    P.note (fun b : α => cable P x y b) =
      P.note (fun b : α => P.mark (.tag {x.val, y.val} (code α b))) := by
  simp only [cable, sticker, P.note_t, ← P.note_mark_zip]
  apply P.note_mark_eq
  intro i b c
  by_cases h : i.val = x.val <;> by_cases e : i.val = y.val <;>
    simp only [Mark.zip_apply, Mark.tag_apply, Finset.mem_insert, Finset.mem_singleton,
      h, e] <;> simp <;> rintro rfl <;> rfl

end Slide
end OAI.NumberTheory.Langlands.BlochKato.Price

/-!
# Coupling: statement
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Slide

variable {O K I : Type} [CommRing O] [CommRing K] [Algebra O K] {s : Set I}
  (P : Pre O K s)
variable {α β γ L Ω : Type}

/-- Place an array of coupons with marked legs in L.
Each entry `a` has label `j l a` at leg `l`. -/
def place [Fintype L] [Fintype α] [Finite β] (j : L → α → β)
    (T : α → P.V) (f : L → s) : P.V :=
  ∑ a, P.t (P.tprod Finset.univ (fun l => sticker P (f l) (j l a))) (T a)

variable {P} [DecidableEq I]

def dist (q : Charge P) (x y : s) : ℝ := q.width {x.val, y.val}

structure Mass (Ω : Type) [Fintype Ω] where
  wt : Ω → ℝ
  nn ω : 0 ≤ wt ω
  total : ∑ ω, wt ω = 1

def Mass.hit [Fintype Ω] (μ : Mass Ω) (right : Ω → Bool) :=
  ∑ ω, if right ω then μ.wt ω else 0

/-- A leg; positions x (left), y (right), z (intermediate). -/
structure Leg (q : Charge P) [Fintype Ω] (μ : Mass Ω) where
  x : s
  y : s
  z : s
  right : Ω → Bool
  xz : dist q x z = μ.hit right * dist q x y
  zy : dist q z y = (1 - μ.hit right) * dist q x y

def Leg.corner {q : Charge P} [Fintype Ω] {μ : Mass Ω}
    (A : Leg q μ) (ω : Ω) : s :=
  if A.right ω then A.y else A.x

/-- Coupling estimate (`price:geometry:coupling`). -/
def Coupling (q : Charge P) : Prop :=
  ∀ {L Ω α β : Type} [Fintype L] [Fintype Ω] [Fintype α] [Fintype β]
    (μ : Mass Ω) (A : L → Leg q μ) (j : L → α → β) (T : α → P.V),
    let cost (f : L → s) := q.h (place P j T f)
    let z l := (A l).z
    let corner ω l := (A l).corner ω
    0 < cost z →
      (∀ ω, 0 < cost (corner ω)) ∧
      Real.log (cost z) ≤ ∑ ω, μ.wt ω * Real.log (cost (corner ω))

end Slide
end OAI.NumberTheory.Langlands.BlochKato.Price
