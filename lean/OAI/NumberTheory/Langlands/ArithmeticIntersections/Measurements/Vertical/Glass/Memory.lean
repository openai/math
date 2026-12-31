module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.LocalScene
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.BookLemmas
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.AtomTrial

/-!
Record backgrounds for vertical estimates. They are states realized by
single atoms, so convexity still applies with this extra background.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass

open OC Oscillator Literal Filter

section Probe

variable {D : ProbeData} {L : Type} [Finite L]

def Realized (A : State D L) : Prop :=
  ∃ a, Probe.atom a = A.val

theorem Realized.bot : Realized (⊥ : State D L) :=
  ⟨_,Probe.atom_one⟩

theorem Realized.sup {A B : State D L} (h : Realized A) (k : Realized B) :
    Realized (A ⊔ B) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  exact ⟨_,by rw [State.val_sup, ← ha, ← hb, Probe.atom_mul_atom]⟩

theorem Realized.eval {A : State D L} (h : Realized A) (bg) :
    ∃ b, ∀ x : Probe D L, (A.val * x).eval bg = x.eval b := by
  obtain ⟨a,ha⟩ := h
  exact ⟨_,fun x ↦ by rw [mul_comm, ← ha, Probe.eval_mul_atom]⟩

theorem erase {A B : State D L} (h : A ≤ B) (x : Probe D L) :
    B.val * (A.val * x) = B.val * x := by
  rw [← mul_assoc, ← State.val_sup,sup_eq_left.mpr h]

end Probe

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type}
variable [Finite L] {c : LocalScene p N} {A B : State c.D.data L}

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed in
theorem Realized.memo (c : LocalScene p N) (t : ℝ) (k : L → L) :
    Realized (c.D.record (0,t) k) := by
  unfold Realized
  simp only [Scene.val_record,Scene.score,Scene.tag]
  rw [c.D.token_eq ((Runnable.scalar ..).spot (.single ..) k)]
  exact c.D.ofTrial_atom _

/-- The state includes a record allowing one to select the right value
of any table controlled by `r`. -/
def Keeps (c : LocalScene p N) (A : State c.D.data L) (t : ℝ) (r : L → L → Prop) : Prop :=
  ∃ k : L → L, (∀ l, r (k l) l) ∧ c.D.record (0,t) k ≤ A

variable {r : L → L → Prop} {t : ℝ}

theorem Keeps.mono (h : Keeps c A t r) (hab : A ≤ B) : Keeps c B t r := by
  obtain ⟨k,hk,ha⟩ := h
  exact ⟨k,hk,ha.trans hab⟩

theorem keeps_free (h : ∀ l l', r l l') : Keeps c A t r := by
  cases isEmpty_or_nonempty L
  · refine ⟨id, fun l ↦ h .., ?_⟩
    have : c.D.record (0,t) (id : L → L) = c.D.record (0,t) (fun _ ↦ ()) :=
      c.D.record_eq _ fun l ↦ isEmptyElim l
    simp [this]
  · obtain ⟨l⟩ := ‹Nonempty L›
    exact ⟨fun _ ↦ l, h l, by simp⟩

def height (L : Type) [Finite L] : ℝ :=
  Real.log (Nat.card (Option L))

theorem height_nonneg (L : Type) [Finite L] : 0 ≤ height L :=
  Real.log_nonneg (by exact_mod_cast Nat.card_pos (α := Option L))

theorem copy (c : LocalScene p N) (k : L → L) (u v : ℝ) :
    (c.D.record (0,v) k).val ≤
      (c.D.record (0,u) k).val.shift (|u - v| * height L : ℝ) := by
  classical
  have eq (t : ℝ) : c.D.record (0,t) k = c.D.record (0,t) (some ∘ k) :=
    c.D.record_eq _ (by simp)
  rw [eq u,eq v]
  have h := c.D.records_cost
    (Finset.mem_insert_self (0,u) {(0,v)}) (some ∘ k)
  rw [c.bookLaw.width_pair, Book.distE_fiber] at h
  refine le_trans ?_ h
  exact c.D.record_mem (by simp) _

theorem copy_sup {k : L → L} {u : ℝ} (h : c.D.record (0,u) k ≤ A) (v : ℝ) :
    (A ⊔ c.D.record (0,v) k).val ≤ A.val.shift (|u - v| * height L : ℝ) := by
  rw [State.val_sup]
  calc
    _ ≤ A.val * (c.D.record (0,u) k).val.shift (|u - v| * height L : ℝ) := by
      gcongr
      exact copy c k u v
    _ = _ := by rw [Probe.mul_shift, ← State.val_sup,sup_eq_left.mpr h]

/-- Copy keys a short distance. -/
theorem copy_many {I : Type} (s : Finset I) (u v : I → ℝ) (r : I → L → L → Prop)
    (h : Realized A) (hk : ∀ i ∈ s, Keeps c A (u i) (r i))
    {δ : ℝ} (hd : ∀ i ∈ s, |u i - v i| ≤ δ) :
    ∃ B, Realized B ∧ A ≤ B ∧ (∀ i ∈ s, Keeps c B (v i) (r i)) ∧
      B.val ≤ A.val.shift (δ * (height L * s.card) : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_,h,le_rfl,by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨B,hb,hab,hbk,hb'⟩ := ih (fun j hj ↦ hk _ (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hd _ (Finset.mem_insert_of_mem hj))
    obtain ⟨k,hk',hk''⟩ := hk _ (Finset.mem_insert_self ..)
    refine ⟨_,hb.sup (.memo c (v i) k),hab.trans le_sup_left, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact ⟨k,hk',le_sup_right⟩
      · exact (hbk _ hj).mono le_sup_left
    · apply (Probe.le_shift_trans (copy_sup (hk''.trans hab) (v i)) hb').trans
      apply Probe.shift_mono le_rfl
      rw [← EReal.coe_add,EReal.coe_le_coe_iff,Finset.card_insert_of_notMem hi]
      push_cast
      linarith [mul_le_mul_of_nonneg_right (hd i (Finset.mem_insert_self ..)) (height_nonneg L)]

theorem tiny (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ, 0 < δ ∧ δ * C ≤ ε := by
  refine ⟨ε / (|C| + 1), by positivity, ?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self C]) he.le

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass
