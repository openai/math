module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.Linarith

public import OAI.NumberTheory.Langlands.OfCategoryRank
public import OAI.NumberTheory.Langlands.FreeBasic
import OAI.NumberTheory.Langlands.RawPP.Length.LengthExchange

/-!
# Half-weight extension of length
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Scribe

open NumberTheory.Langlands

open scoped Ac
open bip

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable {C E : Ac.{0}} [Abel E] [Measured E] (H : AF C E)
variable {U W V : C} {X Y Z : E}

local notation "m" => Length.sb (len E)

/-- Predicates from C. -/
abbrev Tame (T : Sb (H W)) := H.pp.Presented T

section
variable (s : Mor X (H W)) (P : Sb X)

/-- Weight: optimize size, paying half price for constraints on
the hidden coordinate s. -/
def wt : ℝ :=
  ⨆ T : {T : Sb (H W) // Tame H T}, m (P ⊓ s.pull T.val) - m T.val / 2

lemma wt_le {r} :
    wt H s P ≤ r ↔ ∀ T, Tame H T → m (P ⊓ s.pull T) - m T / 2 ≤ r := by
  have : Nonempty {T : Sb (H W) // Tame H T} := ⟨⟨⊥,.bot ..⟩⟩
  rw [wt, ciSup_le_iff, Subtype.forall]
  refine ⟨m P, ?_⟩
  rintro _ ⟨T,rfl⟩
  exact (sub_le_self _ (div_nonneg ((len E).sb_nonneg _) (by norm_num))).trans
    ((len E).sb_mono inf_le_left)

lemma test {T} (h : Tame H T) : m (P ⊓ s.pull T) - m T / 2 ≤ wt H s P :=
  (wt_le H s P).mp le_rfl _ h

lemma wt_mono : Monotone (wt H s) :=
  fun _ _ h => (wt_le ..).mpr fun _ k =>
    (sub_le_sub ((len E).sb_mono (inf_le_inf h le_rfl)) le_rfl).trans (test H _ _ k)

lemma wt_cap : wt H s P ≤ m P :=
  (wt_le ..).mpr fun _ _ => (sub_le_self _ (div_nonneg ((len E).sb_nonneg _) (by norm_num))).trans
    ((len E).sb_mono inf_le_left)

lemma wt_full (h : P ≤ s.ker) : wt H s P = m P := by
  refine (wt_cap ..).antisymm ?_
  simpa [inf_eq_left.mpr h] using test H s P (T := ⊥) (.bot ..)

@[simp] lemma wt_bot : wt H s ⊥ = 0 :=
  (wt_full _ _ _ bot_le).trans ((len E).sb_bot _)

end

/-- Additivity along maps that do not change the hidden reading. -/
lemma wt_push (t : Mor Y (H W)) (b : Mor X Y) (P : Sb X) :
    wt H (b ≫ₐ t) P = wt H t (b.push P) + m (P ⊓ b.ker) := by
  apply eq_of_forall_ge_iff
  intro r
  rw [← le_sub_iff_add_le, wt_le, wt_le]
  refine forall_congr' fun T => imp_congr_right fun _ => ?_
  rw [Mor.seq_pull, ← Mor.push_inf_pull, ← (len E).sb_push_add b
    (P ⊓ b.pull (t.pull T)), inf_assoc, inf_eq_right.mpr (b.ker_le_pull _)]
  constructor <;> intro h <;> linarith

private lemma exchange (b : Mor X Y) (P : Sb X) (Q : Sb Y) :
    m (P ⊓ b.pull Q) + m (b.push P ⊔ Q) = m P + m Q :=
  (len E).toPP.exchange b P Q

/-- Key inequality. Exchange simultaneously in the relation
and in its test. -/
theorem wt_exchange (s : Mor X (H W)) (t : Mor Y (H V)) (b : Mor X Y)
    (f : Mor W V) (h : b ≫ₐ t = s ≫ₐ H.map f) (P : Sb X) (Q : Sb Y) :
    wt H s P + wt H t Q ≤ wt H s (P ⊓ b.pull Q) + wt H t (b.push P ⊔ Q) := by
  rw [← le_sub_iff_add_le, wt_le]
  intro T hT
  rw [le_sub_iff_add_le, add_comm _ (wt H t Q), ← le_sub_iff_add_le, wt_le]
  intro D hD
  have a := test H s (P ⊓ b.pull Q) (T := T ⊓ (H.map f).pull D) (hT.inf (hD.pre f))
  rw [Mor.pull_inf, ← Mor.seq_pull, ← h, Mor.seq_pull, inf_inf_inf_comm,
    ← Mor.pull_inf] at a
  have u := test H t (b.push P ⊔ Q) (T := (H.map f).push T ⊔ D) ((hT.map f).sup hD)
  have k : b.push (P ⊓ s.pull T) ⊔ (Q ⊓ t.pull D) ≤
      (b.push P ⊔ Q) ⊓ t.pull ((H.map f).push T ⊔ D) := by
    refine le_inf (sup_le_sup (b.push_mono inf_le_left) inf_le_left)
      (sup_le ?_ (inf_le_right.trans (t.pull_mono le_sup_right)))
    rw [Mor.push_le_iff, ← Mor.seq_pull, h, Mor.seq_pull]
    exact inf_le_right.trans (s.pull_mono (Mor.push_le_iff.mp le_sup_left))
  linarith only [a,u,(len E).sb_mono k, exchange b (P ⊓ s.pull T) (Q ⊓ t.pull D),
    exchange (H.map f) T D]

end OAI.ArithmeticGeometry.Langlands.Scribe
