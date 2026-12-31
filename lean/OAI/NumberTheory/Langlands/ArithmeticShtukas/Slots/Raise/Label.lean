module

public import OAI.NumberTheory.Langlands.Length.LengthBasic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

/-!
# Length estimates for slots

Used for thin-slot patch comparisons, grade telescoping, and
interpolation. All in measured abelian categories.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise

open scoped Ac
variable {C : Ac} [Abel C] [Measured C]
local notation "L" => (len C)
local notation "ℓ" => Length.sb (len C)
local notation "λₗ" => Length.rk (len C)

variable {X Y Z : C}

/-- Rank lost upon restricting to the kernel of another map.
The right side is good for grade telescoping. -/
lemma restrict_loss (f : Mor X Y) (p : Mor X Z) :
    λₗ f - ℓ (f.push p.ker) = λₗ p - ℓ (p.push f.ker) := by
  have h := (L).sb_push_add f p.ker
  rw [inf_comm] at h
  linarith [(L).sb_push_add p f.ker, (L).ker_add_rk f, (L).ker_add_rk p]

/-- Perturbation bound on any restricted input. -/
lemma restrict_error (f g : Mor X Y) (s : Sb X) :
    ℓ (f.push s) ≤ ℓ (g.push s) + λₗ (f-g) := by
  apply le_trans _ ((L).sb_sup_le (g.push s) (f-g).range)
  apply (L).sb_mono
  rintro _ ⟨x, hx, rfl⟩
  exact Sb.mem_sup_iff.mpr ⟨_, ⟨x, hx, rfl⟩, x, Mor.sub_apply ..⟩

lemma restrict_loss_le (f : Mor X Y) {s t : Sb X} (ht : t ≤ s) :
    ℓ (f.push s) - ℓ (f.push t) ≤ ℓ s - ℓ t := by
  have h : t ⊓ f.ker ≤ s ⊓ f.ker := inf_le_inf_right _ ht
  linarith [(L).sb_mono h, (L).sb_push_add f s, (L).sb_push_add f t]

lemma restrict_codim (f : Mor X Y) (t : Sb X) :
    λₗ f ≤ ℓ (f.push t) + (L X - ℓ t) := by
  have h := restrict_loss_le f (le_top : t ≤ ⊤)
  rw [Mor.push_top, Length.sb_top, ← Length.rk] at h
  linarith

variable {ι : Type} {A B : ι → C}

/-- Joint kernel for finitely many rows. -/
def joint (p : ∀ i, Mor X (A i)) (a : Finset ι) : Sb X :=
  a.inf fun i => (p i).ker

omit [Measured C] in
lemma joint_le {a : Finset ι} (p : ∀ i, Mor X (A i)) {i : ι} (hi : i ∈ a) :
    joint p a ≤ (p i).ker :=
  Finset.inf_le hi

lemma joint_insert_drop [DecidableEq ι] (p : ∀ i, Mor X (A i)) (i : ι)
    (a : Finset ι) (s : Sb X) :
    ℓ (s ⊓ joint p a) - ℓ (s ⊓ joint p (insert i a)) =
      ℓ ((p i).push (s ⊓ joint p a)) := by
  unfold joint
  rw [Finset.inf_insert, inf_comm (p i).ker, ← inf_assoc]
  exact sub_eq_iff_eq_add.mpr ((L).sb_push_add ..).symm

/-- Upper estimate: each separate row. -/
lemma joint_loss (p : ∀ i, Mor X (A i)) (a : Finset ι) (s : Sb X) :
    ℓ s - ℓ (s ⊓ joint p a) ≤ ∑ i ∈ a, ℓ ((p i).push s) := by
  classical
  induction a using Finset.induction_on with
  | empty => simp [joint]
  | @insert i a hi ih =>
    rw [Finset.sum_insert hi]
    have h := (p i).push_mono (inf_le_left (b := joint p a) (a := s))
    linarith [(L).sb_mono h, joint_insert_drop p i a s]

lemma joint_upper (p : ∀ i, Mor X (A i)) (a : Finset ι) (s : Sb X) :
    ℓ s ≤ ℓ (joint p a) + ∑ i ∈ a, ℓ ((p i).push s) := by
  linarith [joint_loss p a s, (L).sb_mono (inf_le_right (a := s) (b := joint p a))]

/-- Lower estimate: if each row is hot even leaving earlier rows zero. -/
lemma loss_joint (p : ∀ i, Mor X (A i)) (a : Finset ι) (s : Sb X)
    (cost : ι → ℝ)
    (h : ∀ i ∈ a, ∀ b : Finset ι, b ⊆ a → i ∉ b →
      cost i ≤ ℓ ((p i).push (s ⊓ joint p b))) :
    ∑ i ∈ a, cost i ≤ ℓ s - ℓ (s ⊓ joint p a) := by
  classical
  induction a using Finset.induction_on with
  | empty => simp [joint]
  | @insert i a hi ih =>
    specialize ih fun j hj b hb =>
      h j (Finset.mem_insert_of_mem hj) b (hb.trans (Finset.subset_insert ..))
    rw [Finset.sum_insert hi]
    linarith [joint_insert_drop p i a s, h i (by simp) a (by simp) hi]

section Compare

variable (p : ∀ i, Mor X (A i)) (q : ∀ i, Mor Y (B i))
variable (f : Mor X Y) (g : ∀ i, Mor (A i) (B i))

def fiberLoss (i : ι) : ℝ := λₗ ((f ≫ₐ q i) - (p i ≫ₐ g i))

lemma fiber_error (i : ι) (s : Sb X) :
    ℓ ((q i).push (f.push s)) ≤ ℓ ((g i).push ((p i).push s)) + fiberLoss p q f g i := by
  rw [← Mor.seq_push, ← Mor.seq_push]
  exact restrict_error ..

lemma error_fiber (i : ι) (s : Sb X) :
    ℓ ((p i).push s) ≤
      ℓ ((q i).push (f.push s)) + ℓ ((g i).ker) + fiberLoss p q f g i := by
  have h := restrict_error (p i ≫ₐ g i) (f ≫ₐ q i) s
  rw [Mor.seq_push, Mor.seq_push, ← neg_sub, Length.rk_neg] at h
  have h' : (p i).push s ⊓ (g i).ker ≤ (g i).ker := inf_le_right
  unfold fiberLoss
  linarith [(L).sb_push_add (g i) ((p i).push s), (L).sb_mono h']

def jointLoss (a : Finset ι) : ℝ := ∑ i ∈ a, fiberLoss p q f g i

lemma upper_squares (a : Finset ι) :
    λₗ f ≤ (∑ i ∈ a, λₗ (g i)) + ℓ (joint q a) + jointLoss p q f g a := by
  refine (joint_upper q a f.range).trans ?_
  rw [add_comm _ (ℓ (joint q a)), add_assoc]
  gcongr
  unfold jointLoss
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← Mor.push_top]
  refine (fiber_error p q f g i ⊤).trans ?_
  exact add_le_add_left ((L).sb_mono ((g i).push_le_range _)) _

lemma lower_squares (a : Finset ι) (size : L X = ∑ i ∈ a, L (A i)) :
    (∑ i ∈ a, λₗ (g i)) ≤ λₗ f + ℓ (joint p a) + jointLoss p q f g a := by
  have h : ℓ f.ker ≤ ℓ (joint p a) + (L X - (∑ i ∈ a, λₗ (g i)) + jointLoss p q f g a) := by
    refine (joint_upper p a f.ker).trans ?_
    gcongr
    unfold jointLoss
    rw [size, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have h' := error_fiber p q f g i f.ker
    rw [Mor.push_ker, Mor.push_bot, Length.sb_bot] at h'
    linarith [(L).ker_add_rk (g i)]
  linarith [(L).ker_add_rk f]

/-- Separation step in patch independence. If the block `j` is exactly
zero, one may add it to the list of rows to keep zero on output.
Remaining losses measured by square errors and kernel of block `i`. -/
lemma separate [DecidableEq ι] (G a : Finset ι) (i j : ι) (hi : i ∈ G)
    (hn : i ∉ insert j a) (ha : insert j a ⊆ G) (hz : g j = 0) :
    ℓ ((p i).push (joint p a)) ≤
      ℓ ((q i).push (joint q (insert j a))) + ℓ (g i).ker + jointLoss p q f g G := by
  let b := insert j a
  let s := f.push (joint p a)
  have h : ℓ s - ℓ (s ⊓ joint q b) ≤ jointLoss p q f g b := by
    refine (joint_loss q b s).trans (Finset.sum_le_sum fun k hk => ?_)
    have h' := fiber_error p q f g k (joint p a)
    suffices z : (g k).push ((p k).push (joint p a)) = ⊥ by simpa [z] using h'
    rcases Finset.mem_insert.mp hk with rfl|hk
    · simp [hz]
    · have hz' := (p k).push_mono (joint_le p hk)
      rw [Mor.push_ker, le_bot_iff] at hz'
      simp [hz']
  have d : fiberLoss p q f g i + jointLoss p q f g b ≤ jointLoss p q f g G := by
    unfold jointLoss
    rw [← Finset.sum_insert (show i ∉ b from hn)]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.insert_subset hi ha) (fun _ _ _ => (L).rk_nonneg _)
  have h₁ : s ⊓ joint q b ≤ s := inf_le_left
  have h₂ : s ⊓ joint q b ≤ joint q b := inf_le_right
  linarith [error_fiber p q f g i (joint p a), restrict_loss_le (q i) h₁,
    (L).sb_mono ((q i).push_mono h₂)]

end Compare

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise
