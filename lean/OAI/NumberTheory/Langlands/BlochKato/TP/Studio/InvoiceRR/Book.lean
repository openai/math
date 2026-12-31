module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.InvoiceOps
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Numerical hypotheses for Invoice
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter
open scoped Topology

namespace InvoiceRR

variable {P S : Type} [AddCommGroup P] [Lattice P]
  [AddCommGroup S] [PartialOrder S] [Turn S]

/-- Data abstracting away the DC machinery. -/
structure Book (t : Bed P S ℝ) (a : Roads S) (k : Finset ℕ → ℝ) where
  /-- Euler length -/
  χ : Set (Twist P S) → Twist P S → ℝ
  ok : t.OK
  diff {l : Route P S} {c} (hl : (l.cons c).Legal a) (d) :
    χ (l.cons c).cuts d = χ l.cuts d - χ l.cuts (d - c.val)
  disjoint {l : Route P S} (hl : l.Legal a) {i p q} (hm : mark i p ∈ l.cuts)
    (hpq : p ⊓ q = 0) (d) : χ l.cuts (d + mark i q) = χ l.cuts d
  zero {l : Route P S} (hl : l.Legal a) (hl' : l.pay = l.used) {d : Twist P S}
    (free : t.Pays (l.pay : Set ℕ)ᶜ d.2 0) {i} (hi : i ∉ l.pay) (hw : t.w d i = 0) :
    χ l.cuts d = 0
  lead {I : Finset ℕ} {d v : Twist P S} (hd : d.axes ⊆ I)
    (hv : v.axes ⊆ I) (hv' : v.2 = 0) (pos : ∀ i ∈ I, 0 < t.shift v i) :
    Tendsto (fun n : ℕ => χ ∅ (d + n • v) / (n : ℝ)^I.card)
      atTop (𝓝 (k I * ∏ i ∈ I, t.shift v i))

section
omit [Lattice P] [PartialOrder S] [Turn S]

lemma axes_mark_mem {i : ℕ} {I : Finset ℕ} (hi : i ∈ I) (p : P) :
    (mark (S := S) i p).axes ⊆ I := by
  by_cases hp : p = 0
  · simp [hp]
  simpa [Twist.axes_mark i hp]

lemma axes_nsmul {d : Twist P S} {I : Finset ℕ} (hd : d.axes ⊆ I) (n : ℕ) :
    Twist.axes (n • d) ⊆ I := by
  induction n with
  | zero => simp
  | succ _ ih =>
    rw [succ_nsmul]
    exact Twist.axes_add_subset ih hd

end

variable {t : Bed P S ℝ} {a : Roads S} {k : Finset ℕ → ℝ}
  (B : Book t a k) {d : Twist P S} {I : Finset ℕ}

/-- Goal for a given axis block and route. -/
def Book.Pays (I : Finset ℕ) (l : Route P S) : Prop :=
  ∀ ⦃d : Twist P S⦄, d.axes ⊆ I → t.Pays (l.pay : Set ℕ)ᶜ d.2 0 →
    B.χ l.cuts d = k I * l.fee t * ∏ i ∈ I \ l.pay, t.w d i

lemma Book.pays_of_full {l : Route P S} (hp : l.pay = I)
    (h : ∀ ⦃d : Twist P S⦄, d.axes ⊆ I → B.χ l.cuts d = k I * l.fee t) :
    B.Pays I l := by
  intro d hd _
  simp [h hd, hp]

include B

lemma Book.pole_nonneg {p : P} (hp : 0 ≤ p) : 0 ≤ t.pole p := by
  simpa using B.ok.pole_mono hp

lemma Book.pole_exists {r : ℝ} (hr : 0 ≤ r) : ∃ p : P, 0 ≤ p ∧ t.pole p = r := by
  obtain ⟨p,hp,-,he⟩ := B.ok.fresh 0 r le_rfl hr
  exact ⟨_,hp,he⟩

end InvoiceRR

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
