module

public import OAI.NumberTheory.BSD.Cat.Grid.RectDefs

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.Rect

variable {L M P : Type*} [ValLat L] [BoundedOrder L]
  [ValLat M] [BoundedOrder M] [ValLat P] [BoundedOrder P]

variable (R : Rect L M P) (X : P)

/-- Leak on a grade. -/
def leak (a b : L) (y : M) : ℝ := gap (X ⊓ R.left b) (R.cross a y)

variable [Strict P]

lemma leak_inf (X' : P) (a b : L) (y y' : M) :
    R.leak (X ⊓ X') a b (y ⊓ y') ≤ R.leak X a b y + R.leak X' a b y' := by
  unfold leak
  rw [cross_inf_right, inf_inf_distrib_right]
  exact gap_inf_le ..

lemma leak_restrict (c a b : L) (y : M) :
    R.leak X (c ⊓ a) (c ⊓ b) y ≤ R.leak X a b y := by
  unfold leak
  rw [map_inf, inf_left_comm, cross_inf_left]
  exact (gap_anti_right _ (inf_le_inf (R.left_le_cross ..) le_rfl)).trans (gap_inf_left_le ..)

/-- Rank of the graded cut is controlled by the size of the model rectangle plus leakage. -/
lemma rank_leak {a b : L} (hab : a ≤ b) (y : M) :
    len (X ⊓ R.left b) - len (X ⊓ R.left a) ≤
      (len b - len a) * len y + R.leak X a b y := by
  calc
    _ = gap (X ⊓ R.left b) (R.left a) := by
      rw [gap_eq, inf_assoc, inf_eq_right.mpr (R.left_mono hab)]
    _ ≤ gap (X ⊓ R.left b) (R.cross a y ⊓ R.left b) +
        gap (R.cross a y ⊓ R.left b) (R.left a) := gap_triangle ..
    _ = _ := by
      rw [add_comm]
      congr 1
      · rw [cross_inf_left_cyl, inf_eq_right.mpr hab, gap_sup', gap_eq,
          inf_comm, left_inf_box, inf_eq_left.mpr hab, len_box, len_box, sub_mul]
      · unfold leak gap
        rw [inf_comm (R.cross _ _), ← inf_assoc,
          inf_eq_left.mpr (show X ⊓ R.left b ≤ R.left b from inf_le_right)]

open Relation

open Filter Topology in
lemma _root_.OAI.NumberTheory.BSD.Induce.le_eps {a b : ℝ} (c : ℝ) (h : ∀ ε : ℝ, 0 < ε → a ≤ b + ε * c) : a ≤ b := by
  simpa using ge_of_tendsto (x := 𝓝[>] (0 : ℝ))
    (((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const c).const_add b)
    (eventually_nhdsWithin_of_forall h)

/-- Filtrations with small relative leakage give an intersected-rank bound. -/
lemma rank_leak_chain (h : ℝ)
    (hc : ∀ ε : ℝ, 0 < ε → ReflTransGen (fun a b => a ≤ b ∧
      ∃ y, len y = h ∧ R.leak X a b y ≤ ε * (len b - len a)) ⊥ ⊤)
    (c : L) :
    len (X ⊓ R.left c) ≤ len c * h := by
  refine Induce.le_eps (len (⊤ : L)) fun ε hε => ?_
  have hr := hc ε hε
  rw [← inf_top_eq c]
  generalize (⊤ : L) = b at hr ⊢
  induction hr with
  | refl =>
      simp only [inf_bot_eq, map_bot, R.len_bot, R.len_bot_left, zero_mul, mul_zero, zero_add,
        le_refl]
  | @tail a b _ step ih =>
      obtain ⟨hab, y, hy, hk⟩ := step
      have h1 := R.rank_leak X (inf_le_inf (le_refl c) hab) y
      rw [hy] at h1
      have h2 := (R.leak_restrict X c a b y).trans hk
      linarith only [ih, h1, h2]

omit [Strict P] in
/-- Equality case for intersected-rank bound at rate `h`. -/
def Balanced (h : ℝ) (a : L) : Prop := len (X ⊓ R.left a) = len a * h

omit [Strict P] in
lemma balanced_bot (h : ℝ) : R.Balanced X h ⊥ := by
  rw [Balanced, map_bot, inf_bot_eq, R.len_bot, R.len_bot_left, zero_mul]

variable {R X} {h : ℝ} (hX : ∀ a, len (X ⊓ R.left a) ≤ len a * h) {a b : L}
include hX

private lemma Balanced.mixed (ha : R.Balanced X h a) (hb : R.Balanced X h b) :
    R.Balanced X h (a ⊓ b) ∧ R.Balanced X h (a ⊔ b) ∧
    X ⊓ R.left (a ⊔ b) = X ⊓ R.left a ⊔ X ⊓ R.left b := by
  have hv := len_val (X ⊓ R.left a) (X ⊓ R.left b)
  rw [ha, hb, ← add_mul, ← len_val a b, add_mul, ← inf_inf_distrib_left, ← map_inf] at hv
  have hl : X ⊓ R.left a ⊔ X ⊓ R.left b ≤ X ⊓ R.left (a ⊔ b) :=
    sup_le (inf_le_inf le_rfl (R.left_mono le_sup_left))
      (inf_le_inf le_rfl (R.left_mono le_sup_right))
  obtain ⟨hi, hs⟩ :=
    (add_eq_add_iff_eq_and_eq (hX _) ((len_mono hl).trans (hX _))).mp hv
  exact ⟨hi, (hX _).antisymm (hs.ge.trans (len_mono hl)),
    (eq_of_len hl ((hX _).trans hs.ge)).symm⟩

lemma Balanced.inf (ha : R.Balanced X h a) (hb : R.Balanced X h b) :
    R.Balanced X h (a ⊓ b) :=
  (ha.mixed hX hb).1

lemma Balanced.sup (ha : R.Balanced X h a) (hb : R.Balanced X h b) :
    R.Balanced X h (a ⊔ b) :=
  (ha.mixed hX hb).2.1

lemma Balanced.inf_left_sup (ha : R.Balanced X h a) (hb : R.Balanced X h b) :
    X ⊓ R.left (a ⊔ b) = X ⊓ R.left a ⊔ X ⊓ R.left b :=
  (ha.mixed hX hb).2.2

variable (R X)

lemma leak_quot {c : L} (hc : R.Balanced X h c) (a) (hb : R.Balanced X h b) (y) :
    R.leak X (c ⊔ a) (c ⊔ b) y ≤ R.leak X a b y := by
  unfold leak
  rw [hc.inf_left_sup hX hb, ← left_sup_cross]
  exact (gap_mono_left (sup_le_sup inf_le_right le_rfl) _).trans (gap_sup_left_le ..)

lemma leak_clamp {c d : L} (hc : R.Balanced X h c) (hd : R.Balanced X h d)
    (a) (hb : R.Balanced X h b) (y) :
    R.leak X (c ⊔ d ⊓ a) (c ⊔ d ⊓ b) y ≤ R.leak X a b y :=
  (R.leak_quot X hX hc _ (hd.inf hX hb) y).trans (R.leak_restrict ..)

end OAI.NumberTheory.BSD.Rect
