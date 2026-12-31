module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Label
public import OAI.NumberTheory.Langlands.Tau
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Diagonal dominance through one width

As used in Gauss interpolation (each diagonal block is a scalar of
the same depth times a through isomorphism). We prove that all rows
can be set simultaneously at that depth, using inputs in the sum
of the columns.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise

open scoped Ac
variable {C : Ac} [Abel C]
local notation "L" => (len C)
local notation "ℓ" => Length.sb (len C)
local notation "λₗ" => Length.rk (len C)

variable {ι : Type} {X Y : C}

/-- Sum of the columns, for a finite index set. -/
def cols (c : ι → Mor Y X) (a : Finset ι) : Sb X :=
  a.sup fun i => (c i).range

lemma push_cols_le {c : ι → Mor Y X} {a : Finset ι} {Z : C} {f : Mor X Z} {s : Sb Z}
    (h : ∀ i ∈ a, (c i ≫ₐ f).range ≤ s) :
    f.push (cols c a) ≤ s :=
  Mor.push_le_iff.mpr (Finset.sup_le fun i hi =>
    Mor.push_le_iff.mp (by rw [← Mor.range_seq]; exact h i hi))

private def Can (s : Sb X) (r : ι → Mor X Y) (a : Finset ι) (v : Sb Y) : Prop :=
  ∀ y : ι → El Y, (∀ i ∈ a, y i ∈ v) →
    ∃ x ∈ s, ∀ i ∈ a, r i x = y i

/-- Lift each row separately using the known solution at worse depth,
then combine by linearity. -/
private lemma improve {s : Sb X} {r : ι → Mor X Y} {a : Finset ι} {v w : Sb Y}
    (good : Can s r a w)
    (one : ∀ i ∈ a, ∀ y ∈ v, ∃ x ∈ s, r i x = y ∧ ∀ j ∈ a, i ≠ j → r j x ∈ w) :
    Can s r a v := by
  classical
  intro y hy
  have claim (b : Finset ι) (hb : b ⊆ a) :
      ∃ x ∈ s, ∀ j ∈ a, r j x = if j ∈ b then y j else 0 := by
    induction b using Finset.induction_on with
    | empty => exact ⟨0, s.zero_mem, by simp⟩
    | @insert i b hi ih =>
      obtain ⟨x₀, hx₀, h₀⟩ := ih (Finset.subset_insert .. |>.trans hb)
      have ha := hb (Finset.mem_insert_self ..)
      obtain ⟨x, hx, e, f⟩ := one i ha (y i) (hy i ha)
      obtain ⟨z, hz, g⟩ := good (fun j => if j = i then 0 else r j x) (by
        intro j hj; split
        · exact w.zero_mem
        · exact f j hj (Ne.symm ‹_›))
      refine ⟨x₀ + (x-z), s.add_mem hx₀ (s.sub_mem hx hz), ?_⟩
      intro j hj
      by_cases h : j = i
      · subst j; simp [h₀ i hj, hi, e, g i hj]
      · simp [h₀ j hj, g j hj, h]
  obtain ⟨x, hx, h⟩ := claim a le_rfl
  exact ⟨x, hx, fun i hi => (h i hi).trans (ite_eq_left hi)⟩

private lemma can_lifts {s : Sb X} {r : ι → Mor X Y} {a : Finset ι} {v : Sb Y}
    (h : Can s r a v)
    {i : ι} (hi : i ∈ a) {b : Finset ι} (hb : b ⊆ a) (hn : i ∉ b) :
    v ≤ (r i).push (s ⊓ joint r b) := by
  classical
  intro y hy
  obtain ⟨x, hx, e⟩ := h (fun j => if j = i then y else 0)
    (fun j _ => by split; exact hy; exact v.zero_mem)
  refine ⟨x, ⟨hx, ?_⟩, (e i hi).trans (ite_eq_left rfl)⟩
  have rel (j : ι) (hj : j ∈ b) : r j x = 0 :=
    (e j (hb hj)).trans (ite_eq_right (by rintro rfl; exact hn hj))
  clear hn hb
  unfold joint
  induction b using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih =>
    rw [Finset.inf_insert]
    exact ⟨rel _ (by simp), ih (fun j hj => rel j (by simp [hj]))⟩

/-- Quantitative diagonal dominance assumptions: clear one scalar
on the diagonal; other squares are later. -/
structure Diagonal [Tau C] (c : ι → Mor Y X) (r : ι → Mor X Y) (a : Finset ι)
    (t d : ℝ) : Prop where
  nonneg : 0 ≤ t
  killed (z : ℝ) (h : d ≤ z) : tau z Y = 0
  diag : ∀ i ∈ a, (tau t Y).range ≤ (c i ≫ₐ r i).range
  margin : ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ a, ∀ j ∈ a, i ≠ j →
    (c i ≫ₐ r j).range ≤ (tau (t + δ) Y).range

variable [Tau C] {c : ι → Mor Y X} {r : ι → Mor X Y} {a : Finset ι} {t d : ℝ}

private lemma Diagonal.can (h : Diagonal c r a t d) :
    Can (cols c a) r a (tau t Y).range := by
  obtain ⟨δ, hδ, off⟩ := h.margin
  have claim (n : ℕ) (u : ℝ) (hu : 0 ≤ u) (hn : d ≤ t + u + n * δ) :
      Can (cols c a) r a (tau (t+u) Y).range := by
    induction n generalizing u with
    | zero =>
      rw [h.killed _ (by simpa using hn), Mor.range_zero]
      intro y hy
      exact ⟨0, (cols c a).zero_mem, fun i hi => by
        rw [show y i = 0 from hy i hi]; simp⟩
    | succ n ih =>
      refine improve (ih (δ+u) (add_nonneg hδ.le hu)
        (by push_cast at hn; linarith)) ?_
      rw [← add_assoc, tau_add (add_nonneg h.nonneg hδ.le) hu, Mor.range_seq,
        tau_add h.nonneg hu, Mor.range_seq]
      rintro i hi _ ⟨y, hy, rfl⟩
      obtain ⟨x, rfl⟩ := h.diag i hi hy
      have hc : (c i).range ≤ cols c a :=
        Finset.le_sup (f := fun j => (c j).range) hi
      have e (j : ι) :
          r j (c i ((tau u Y).act x)) = (tau u Y).act ((c i ≫ₐ r j).act x) := by
        rw [← Mor.seq_apply (c i), ← Mor.seq_apply, tau_nat, Mor.seq_apply]
      exact ⟨_, hc ⟨_, rfl⟩, e i, fun j hj hij => ⟨_, off i hi j hj hij ⟨_, rfl⟩, (e j).symm⟩⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((d-t)/δ)
  simpa using claim n 0 le_rfl (by linarith [(div_lt_iff₀ hδ).mp hn])

variable [Measured C]

lemma Diagonal.fills (h : Diagonal c r a t d) :
    a.card * λₗ (tau t Y) ≤ ℓ (cols c a) - ℓ (cols c a ⊓ joint r a) := by
  simpa using loss_joint r a (cols c a) (fun _ => λₗ (tau t Y))
    (fun _ hi _ hb hn => (L).sb_mono (can_lifts h.can hi hb hn))

lemma Diagonal.loss (h : Diagonal c r a t d) :
    L X - ℓ (cols c a) ≤ L X - a.card * λₗ (tau t Y) ∧
    ℓ (joint r a) ≤ L X - a.card * λₗ (tau t Y) := by
  constructor
  · linarith [h.fills, (L).sb_nonneg (cols c a ⊓ joint r a)]
  · linarith [h.fills, (L).modular (cols c a) (joint r a),
      (L).sb_le (cols c a ⊔ joint r a)]

omit [Tau C] in
/-- Interpolate from a grid of blocks. Input columns possibly
spectatored by X, output rows by Y. Only require commuting the
large map across rows after starting in a column. -/
lemma interpolate {X' Y' : C}
    (q : ι → Mor X' Y') (f : Mor X X') (g : ι → Mor Y Y')
    (comm : ∀ i ∈ a, ∀ j ∈ a, c i ≫ₐ f ≫ₐ q j = c i ≫ₐ r j ≫ₐ g j) :
    λₗ f ≤ (∑ i ∈ a, λₗ (g i)) +
      ((L X - ℓ (cols c a)) + ℓ (joint q a)) := by
  let s := f.push (cols c a)
  have hi (j : ι) (hj : j ∈ a) : (q j).push s ≤ (g j).range := by
    unfold s
    rw [← Mor.seq_push]
    refine push_cols_le (fun i hi => ?_)
    rw [comm i hi j hj, ← Mor.seq_assoc]
    exact Mor.range_seq_le ..
  have h : ℓ s ≤ ℓ (joint q a) + ∑ i ∈ a, λₗ (g i) :=
    (joint_upper q a s).trans (add_le_add_right
      (Finset.sum_le_sum fun j hj => (L).sb_mono (hi j hj)) _)
  linarith [restrict_codim f (cols c a)]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise
