module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Theater.Offer
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.BLine.PSHBasic

/-!
# From sections to filming

It suffices to build single-factor sections against all compact
traps, with gap errors. The row can be padded; we have put the
auxiliary factor first to match right-padding of reading arrows
by the original row.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

namespace Theater

open BLine Jensen MeasureTheory Set Filter

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C}
  {A B : Row C} {T : Theater K S}
variable {V V' : Set (BLine K)} {b : Box K} {W : Set K} {x : K} {μ : Measure ℝ}
  {r s e : S A} {u : K → S A} {c c' ε δ p q : ℝ} {m n : K → ℝ}

@[expose] def Section (T : Theater K S) (V : Set (BLine K)) (x : K) (H : Set K)
    (u : K → S A) (l d ε : ℝ) : Prop :=
  ∃ (J : Row C) (f : K → S (J * A)),
    SignedOn S V (T.gens V) .pos f ∧
    (∀ z, pt z ∈ V → Between (f z) d) ∧
    (∀ z ∈ H, gap (f z) (S.mul 0 (u z)) ≤ ε) ∧
    gap (S.mul 0 (u x)) (f x) ≤ l + ε

lemma Section.badge {H l d} (a : T.Section V x H u l d ε)
    (he : ε ≤ δ) [IsFiniteMeasure μ]
    {h} (bound : e ≤ shift r h) (tail : μ.real (Ioi (-h)) ≤ c) (k : c * ε ≤ δ) :
    ∃ J, T.Badge V H x μ r e u (c * (l + gap e (u x))) δ d J := by
  obtain ⟨J, f, pos, bet, cheap, low⟩ := a
  have bd : S.mul (0 : S J) e ≤ shift (S.mul 0 r) h := by
    rw [← S.mul_shift]
    exact S.mul_mono le_rfl bound
  have t : T.Token V H x μ (S.mul (0 : S J) r) (S.mul 0 e)
      (fun z => S.mul 0 (u z)) (c * (l + gap e (u x))) δ d := by
    refine ⟨_, pos, bet, fun z hz => (cheap z hz).trans he, (tab_le μ bd _).trans ?_⟩
    have g := (gap_triangle (S.mul 0 e) _ _).trans (add_le_add le_rfl low)
    rw [S.gap_mul_right] at g
    refine (mul_le_mul tail g (gap_nonneg ..) (measureReal_nonneg.trans tail)).trans ?_
    linarith only [k]
  use J
  simpa only [Badge, S.act_mulComm] using t.act (.mulComm ..)

variable [IsAlgClosed K] [CompleteSpace K]

lemma ticket_of_sections (lit : T.Lit u) (bill : WPSHOn T.U m)
    (sections : ∀ b, T.Scene x b → ∀ ε, 0 < ε →
      ∃ V, T.Venue b V ∧
        ∃ d, ∀ H : Set K, H ⊆ W → IsCompact H → x ∉ H → pt '' H ⊆ V →
        T.Section V x H u (cash b x (m x) m) d ε)
    {h} (bound : e ≤ shift r h) (tail : μ.real (Ioi (-h)) ≤ c) :
    T.TicketOn W x μ r e (c * (m x - gap e (u x))) u (fun z => c * m z) := by
  have c0 := measureReal_nonneg.trans tail
  refine ticket lit (bill.const_mul c0) (fun hp b w δ hδ => ?_)
  let ε := δ / (c + 1)
  have he : 0 < ε := by unfold ε; positivity
  have k : (c + 1) * ε = δ := mul_div_cancel₀ _ (by positivity)
  obtain ⟨_, v, d, s⟩ := sections b w ε he
  have eq : cash b x (m x - gap e (u x)) m = cash b x (m x) m + gap e (u x) := by
    unfold cash
    ring
  rw [w.cash_mul bill c0, eq]
  exact ⟨_, v, d, fun H i j k' l =>
    (s H i j k' l).badge (by nlinarith) bound tail (by linarith)⟩

end Theater

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
