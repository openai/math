module

public import OAI.ArithmeticGeometry.Langlands.LAND.Drum.Ticket
import OAI.NumberTheory.Langlands.Tensor.Price.WeakLaw.Product
import OAI.NumberTheory.Langlands.Tensor.Diag

/-! # Slotwise connectors and their cost -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter
open scoped Topology Classical

namespace OAI.ArithmeticGeometry.Langlands.LAND


open NumberTheory.Langlands.ArithmeticIntersections.Sep NumberTheory.Langlands.Tensor

namespace Drum

variable {F S R D C I A : Type} [Field F] [Fintype I]

/-- One leg per slot. -/
def slots (A : Type) (y : I → S) : Format S (I → A) :=
  .pi fun i ↦ .single (y i)

@[simp] lemma slots_at (y : I → S) (s : S) (a b : I → A) :
    (slots A y).eqAt s a b ↔ ∀ i, s = y i → a i = b i := by simp [slots]

lemma slots_const (A : Type) (s : S) :
    slots A (fun _ : I ↦ s) = Format.single s := by
  ext
  simp
  aesop

lemma slots_on {y : I → S} {s : Finset S} (h : ∀ i, y i ∈ s) :
    (slots A y).On s := by
  intro z hz a b
  rw [slots_at]
  exact fun i e ↦ (hz (e ▸ h i)).elim

def conn (g : Price S F) [Finite R] (X Y : Format S R) : WithBot ℝ :=
  g.eval (X.prod Y) (fun p ↦ if p.1 = p.2 then 1 else 0)

/-- Log-size. -/
def lg (A : Type) : ℝ := Real.log (Nat.card A)

lemma lg_nonneg (A : Type) [Finite A] [Nonempty A] : 0 ≤ lg A :=
  Real.log_nonneg (by exact_mod_cast Nat.card_pos)

lemma lg_fun (A : Type) [Finite A] :
    lg (I → A) = Fintype.card I * lg A := by
  cases nonempty_fintype A
  simp [lg, Nat.card_eq_fintype_card, Real.log_pow]

lemma conn_slots [PseudoMetricSpace S] {g : Price S F} (law : g.MetricLaw .trivial)
    (A : Type) [Finite A] [Nonempty A] (y z : I → S) :
    conn g (slots A y) (slots A z) = ↑((∑ i, dist (y i) (z i)) * lg A) := by
  let x (i) : Format S A := .diag {y i,z i} (by simp)
  calc
    _ = g.eval (Format.pi x) (tpi fun _ _ ↦ 1) := by
      refine (g.eval_pad (fun a ↦ (a,a)) ?_ ?_ ?_).symm
      · simp [x, ← forall_and, or_imp]
      · simp [tpi]
      · rintro ⟨a,b⟩ h
        exact ite_eq_right (fun e ↦ h ⟨a, Prod.ext rfl e⟩)
    _ = _ := by
      rw [law.toWeakLaw.pi]
      simp [x, law.toWeakLaw.diag_one, ← Price.gap_def, law.gap_eq,
        Finset.sum_mul, lg, WithBot.coe_sum]

end Drum

end OAI.ArithmeticGeometry.Langlands.LAND
