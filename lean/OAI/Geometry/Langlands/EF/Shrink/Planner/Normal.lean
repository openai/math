module

public import OAI.Geometry.Langlands.EF.Shrink.Planner.API
import Mathlib.Algebra.BigOperators.Ring.Finset
import OAI.Geometry.Langlands.EF.DSLClosure

/-!
# Planner continuation normal form

Pure mathematics.
-/

@[expose] public noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink.Planner

open Page Filter
open scoped Classical

variable {s : Scale}

abbrev Messages (s : Scale) (S : Type) := Cell s × S → RString s

def forget (w : RString s) : Cord := ⟨w.1.val, w.2⟩

lemma forget_inj : Function.Injective (forget (s := s)) := by
  rintro ⟨⟨m, _⟩, a⟩ ⟨⟨n, _⟩, b⟩ eq
  change (⟨m, a⟩ : Cord) = ⟨n, b⟩ at eq
  cases eq
  rfl

def weight {S : Type} [Fintype S] (w : Messages s S) : ℕ := ∑ v, (w v).1.val

def slotWidth (s : Scale) := 3 * s.b^6

/-- Continuation normal form. Variable-length messages with per-assignment total
width cap. Local table depends on the tag and the current fine state. -/
structure Form (a : Bank s) (p : ℕ) where
  D : Type
  [coinBits : Bits D]
  [coinFin : Fintype D]
  S : Type
  [slotFin : Fintype S]
  P : Type
  [pinFin : Fintype P]
  T : Type
  [tagBits : Bits T]
  cap : ℕ
  ok : a.Γ → D → Bool
  j : a.Γ → D → s.Cost
  tag : a.Γ → D → Node s → T
  links : a.Γ → D → Links s S
  pins : a.Γ → D → Pins s p P
  tab : T → Row s → a.X → (P → Cord) → (S → Cord) → (S → Cord) → ℤ

attribute [instance] Form.coinBits Form.coinFin Form.slotFin Form.pinFin Form.tagBits

namespace Form

variable {a : Bank s} {p : ℕ} (u : Form a p)

abbrev Index := u.D × Messages s u.S

def coarse (x : a.Γ × u.D) :
    Bool × s.Cost × (Node s → u.T) × LinkCode s u.S × PinCode s u.P :=
  (u.ok x.1 x.2, u.j x.1 x.2, u.tag x.1 x.2,
   encodeLinks (u.links x.1 x.2), encodePins (u.pins x.1 x.2))

structure Good (len low k : ℕ) : Prop where
  coin : width u.D ≤ len * s.tiny 80
  tag : width u.T ≤ (len+1) * s.b^6
  slot : Fintype.card u.S ≤ s.b^6 + len * (s.b^6+1)
  pin : Fintype.card u.P ≤ s.b^6
  cheap : Via (fun x => (a.enc x.1, x.2)) (s.tiny 80 + len*(s.tiny 80 + 2)) u.coarse
  bound : u.cap ≤ low + len * (Fintype.card (Cell s) * (s.b^6+1) * slotWidth s)
  support : ∀ γ d, u.ok γ d → (s.exp (u.j γ d)).natAbs ≤ k
  small : ∀ t r x q o i, |u.tab t r x q o i| ≤ 1

variable (z : Fin p → Packet s) (x : a.State)

def row (v : u.Index) (c : Cell s) : ℤ :=
  u.tab (u.tag x.1 v.1 c.1) c.2 (x.2 c) ((u.pins x.1 v.1).read z c)
    (fun i => forget (v.2 (c, i))) (fun i => forget (v.2 ((u.links x.1 v.1).src (c, i))))

def term (v : u.Index) : ℚ :=
  if u.ok x.1 v.1 ∧ weight v.2 ≤ u.cap then
    2 ^ s.exp (u.j x.1 v.1) * ((∏ c, u.row z x v c : ℤ) : ℚ)
  else 0

def eval := ∑ v : u.Index, u.term z x v

lemma row_ne {v : u.Index} (h : u.term z x v ≠ 0) (c : Cell s) :
    u.row z x v c ≠ 0 := by
  intro e
  exact h (by simp [term, Finset.prod_eq_zero (Finset.mem_univ c) e])

end Form

variable {a : Bank s} {p k : ℕ}

lemma if_sum {ι : Type} (s : Finset ι) (P : Prop) [Decidable P] (f : ι → ℚ) :
    (if P then ∑ i ∈ s, f i else 0) = ∑ i ∈ s, if P then f i else 0 := by
  split <;> simp_all

namespace Terminal

variable (t : Terminal a p) (low : ℕ)

def normal : Form a p where
  D := Unit
  S := Fin t.d
  P := t.P
  T := t.T
  cap := low
  ok γ _ := t.ok γ
  j γ _ := t.j γ
  tag γ _ := t.tag γ
  links γ _ := t.links γ
  pins γ _ := t.pins γ
  tab h r x q o i :=
    if ∀ j, (o j).1 = t.w h r x j then t.tab h r x q o i else 0

lemma normal_good (h : t.Good k) : (t.normal low).Good 0 low k where
  coin := by change width Unit ≤ _; simp
  tag := by rw [zero_add, one_mul]; exact h.tag
  slot := by change Fintype.card (Fin t.d) ≤ _; simpa using h.slot
  pin := h.pin
  cheap := by
    obtain ⟨f, hf, e⟩ := h.cheap
    rw [zero_mul]
    exact ⟨_, hf.comp (.rewire .fst), fun x => e x.1⟩
  bound := by simp [normal]
  support γ _ := h.support γ
  small _ _ _ _ _ _ := by
    dsimp [normal]
    split
    · exact h.tables ..
    · simp

private lemma cord_ext (w : RString s) {n : ℕ} (e : w.1.val = n) :
    ∃ b : Fin n → Bool, forget w = ⟨n, b⟩ := by
  subst n
  exact ⟨w.2, rfl⟩

lemma normal_eval (h : t.Good k) (z) : t.finish low z = (t.normal low).eval z := by
  funext x
  rw [finish, terminalTensor, contract, Int.cast_sum, Finset.mul_sum, if_sum, Form.eval]
  let u := t.normal low
  have bound v : t.widths x v < s.b^80+1 := Nat.lt_succ_iff.mpr (h.widths ..)
  let emb (y : ∀ v, Fin (t.widths x v) → Bool) : u.Index :=
    ((), fun v => ⟨⟨_, bound v⟩, y v⟩)
  refine @Fintype.sum_of_injective ℚ _ _ ?_ ?_ _ emb ?_ _ _ ?_ ?_
  · intro a b e
    funext v
    exact eq_of_heq (congr_arg_heq Sigma.snd (congrFun (congrArg Prod.snd e) v))
  · rintro ⟨⟨⟩, m⟩ ne
    by_contra nz
    have eq (v : Cell s × Fin t.d) : (m v).1.val = t.widths x v := by
      have nz' := u.row_ne z x nz v.1
      dsimp [Form.row, u, normal] at nz'
      split at nz'
      next hw => exact hw v.2
      exact (nz' rfl).elim
    choose y hy using fun v => cord_ext (m v) (eq v)
    exact ne ⟨y, Prod.ext rfl (funext fun v => forget_inj (hy v).symm)⟩
  · intro y
    rw [Form.term]
    refine if_ctx_congr Iff.rfl (fun _ => ?_) (fun _ => rfl)
    refine congrArg (fun n : ℤ => 2 ^ s.exp (t.j x.1) * (n : ℚ)) ?_
    refine Finset.prod_congr rfl (fun c _ => ?_)
    dsimp [Form.row, normal]
    rw [ite_eq_left (by intro; rfl)]
    rfl

end Terminal
end OAI.Geometry.Langlands.EF.Shrink.Planner
