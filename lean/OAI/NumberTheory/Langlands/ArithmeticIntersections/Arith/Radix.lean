module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Line
public import OAI.NumberTheory.Langlands.TensorScalar
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Radix

A place with a second transition. No second-place data necessary;
just the character on the generic unit and generation by the two sections.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

structure Radix (R : Arith) where
  v : R.Place
  weight : v.weight = 1
  χ : ℝ → Mor (tUnit R.G) (tUnit R.G)
  zero : χ 0 = aid _
  add (s t) : χ (s + t) = χ s ≫ₐ χ t
  steps {s t : ℝ} (h : s ≤ t) :
    ∃ b : Mor (v.line s) (v.line t),
      (v.lineBundle s).map (v.lineBundle t) b = χ (t - s) ∧
      (bip.desc (v.step s t) b).Epic

namespace Radix

attribute [simp] weight zero
variable (r : R.Radix)

theorem isIso (s : ℝ) : (r.χ s).IsIso :=
  ⟨r.χ (-s), by rw [← r.add]; simp, by rw [← r.add]; simp⟩

abbrev l (s : ℝ) : R.C := r.v.line s

def step (s t : ℝ) : Mor (r.l s) (r.l t) :=
  if h : s ≤ t then (r.steps h).choose else 0

def a (t : ℝ) : Mor (tUnit R.C) (r.l t) :=
  r.v.lineUnit.inv ≫ₐ r.v.step 0 t

def b (t : ℝ) : Mor (tUnit R.C) (r.l t) :=
  r.v.lineUnit.inv ≫ₐ r.step 0 t


theorem map_step {s t : ℝ} (h : s ≤ t) :
    (r.v.lineBundle s).map (r.v.lineBundle t) (r.step s t) = r.χ (t - s) := by
  rw [step, dite_eq_left h]
  exact (r.steps h).choose_spec.1

theorem epic_step {s t : ℝ} (h : s ≤ t) : (bip.desc (r.v.step s t) (r.step s t)).Epic := by
  rw [step, dite_eq_left h]
  exact (r.steps h).choose_spec.2

theorem map_a {t : ℝ} (h : 0 ≤ t) :
    R.unit.map (r.v.lineBundle t) (r.a t) = aid _ := by
  rw [a, Bundle.map_seq _ (r.v.lineBundle 0), r.v.map_lineUnit_inv, Mor.aid_seq,
    r.v.map_step h]
  rfl

theorem map_b {t : ℝ} (h : 0 ≤ t) :
    R.unit.map (r.v.lineBundle t) (r.b t) = r.χ t := by
  rw [b, Bundle.map_seq _ (r.v.lineBundle 0), r.v.map_lineUnit_inv, Mor.aid_seq,
    r.map_step h, sub_zero]


/-- The section with generic scalar χ x (usable when 0 ≤ x ≤ t−s). -/
def digit (s t x : ℝ) : Mor (r.l s) (r.l t) :=
  r.step s (s+x) ≫ₐ r.v.step (s+x) t

theorem map_digit {s t x : ℝ} (h : 0 ≤ x) (g : s+x ≤ t) :
    (r.v.lineBundle s).map (r.v.lineBundle t) (r.digit s t x) = r.χ x := by
  rw [digit, Bundle.map_seq _ (r.v.lineBundle (s+x)),
    r.map_step (le_add_of_nonneg_right h), r.v.map_step g, Mor.seq_aid, add_sub_cancel_left]

theorem digit_base {s t : ℝ} (h : s ≤ t) : r.digit s t 0 = r.v.step s t := by
  apply (r.v.lineBundle s).map_injective (r.v.lineBundle t)
  rw [r.v.map_step h, r.map_digit le_rfl (by simpa using h), r.zero]
  rfl

theorem digit_top {s t : ℝ} (h : s ≤ t) : r.digit s t (t-s) = r.step s t := by
  apply (r.v.lineBundle s).map_injective (r.v.lineBundle t)
  rw [r.map_step h, r.map_digit (sub_nonneg.mpr h) (add_sub_cancel s t).le]

/-- The two transition maps applied; we normally twist on the left. -/
def rise (t : ℝ) (X : R.C) : Mor X (r.l t ⊗ₒ X) :=
  (tLUnit X).inv ≫ₐ r.a t ▷ₐ X

def turn (t : ℝ) (X : R.C) : Mor X (r.l t ⊗ₒ X) :=
  (tLUnit X).inv ≫ₐ r.b t ▷ₐ X


theorem rise_nat (t : ℝ) {X Y : R.C} (f : Mor X Y) :
    f ≫ₐ r.rise t Y = r.rise t X ≫ₐ r.l t ◁ₐ f := by
  unfold rise
  rw [raₐ% tLUnit_inv_nat, Mor.seq_assoc, wr_seq_wl, wl_seq_wr]

theorem turn_nat (t : ℝ) {X Y : R.C} (f : Mor X Y) :
    f ≫ₐ r.turn t Y = r.turn t X ≫ₐ r.l t ◁ₐ f := by
  unfold turn
  rw [raₐ% tLUnit_inv_nat, Mor.seq_assoc, wr_seq_wl, wl_seq_wr]

end Radix
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
