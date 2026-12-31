module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Width

/-!
Elementary manipulation of poles and box coordinates.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

variable {P : Type*} [AddCommGroup P]

def cut (B : Box P) (i : ℕ) (p : P) := B - Finsupp.single i p

variable {B C : Box P} {i j : ℕ} {p q : P}

theorem cut_zero (B : Box P) (i) : cut B i 0 = B := by
  rw [cut, Finsupp.single_zero, sub_zero]

theorem cut_comm (B : Box P) (i j) (p q) :
    cut (cut B i p) j q = cut (cut B j q) i p :=
  sub_right_comm _ _ _

theorem cut_add (B : Box P) (i) (p q) :
    cut B i (p+q) = cut (cut B i p) i q := by
  simp only [cut, Finsupp.single_add, sub_add_eq_sub_sub]

theorem cut_at (B : Box P) (i) (p) : cut B i p i = B i - p := by
  rw [cut, Finsupp.sub_apply, Finsupp.single_eq_same]

theorem cut_away (h : i ≠ j) : cut B i p j = B j := by
  rw [cut, Finsupp.sub_apply, Finsupp.single_eq_of_ne h.symm, sub_zero]

namespace Weight

variable [Fuel P] (t : Weight)

theorem w_congr (h : B i = C i) : (t.atBox B).w i = (t.atBox C).w i := by
  rw [atBox_w, atBox_w, h]

theorem w_cut (B : Box P) (i p) :
    (t.atBox (cut B i p)).w i = (t.atBox B).w i - mass p := by
  rw [atBox_w, atBox_w, cut_at, map_sub, add_sub_assoc]

theorem w_away (h : i ≠ j) :
    (t.atBox (cut B i p)).w j = (t.atBox B).w j :=
  t.w_congr (cut_away h)

theorem coeff_cut {I} (hi : i ∈ I) :
    (t.atBox (cut B i p)).coeff I = (t.atBox B).coeff I :=
  t.atBox_congr fun _ hj => cut_away (fun e => hj (e ▸ hi))

theorem vol_cut (B : Box P) (i p) :
    (t.atBox (cut B i p)).vol =
      max ((t.atBox B).w i - mass p) 0 * (t.atBox B).coeff {i} := by
  rw [vol_one _ i, w_cut, coeff_cut t (Finset.mem_singleton_self _)]

end Weight

variable [Lattice P]

def Apart (p q : P) := p ⊓ q = 0

theorem Apart.left (d : Apart p q) : 0 ≤ p :=
  d.ge.trans inf_le_left

theorem Apart.right (d : Apart p q) : 0 ≤ q :=
  d.ge.trans inf_le_right

theorem Apart.symm (d : Apart p q) : Apart q p :=
  (inf_comm ..).trans d

theorem apart_zero (h : 0 ≤ q) : Apart 0 q := inf_eq_left.mpr h

theorem Apart.of_left {r} (d : Apart p q) (hr : 0 ≤ r) (le : r ≤ p) :
    Apart r q :=
  le_antisymm ((inf_le_inf_right _ le).trans d.le) (le_inf hr d.right)

theorem Apart.of_right {r} (d : Apart p q) (hr : 0 ≤ r) (le : r ≤ q) :
    Apart p r :=
  (d.symm.of_left hr le).symm

variable [IsOrderedAddMonoid P]

theorem Apart.join (d : Apart p q) : p ⊔ q = p + q := by
  have e := inf_add_sup p q
  rw [show p ⊓ q = 0 from d, zero_add] at e
  exact e

theorem Apart.add {r} (d : Apart p q) (e : Apart p r) : Apart p (q+r) := by
  refine le_antisymm ?_ (le_inf d.left (add_nonneg d.right e.right))
  have h := inf_le_inf (le_add_of_nonneg_right (a := p) e.right) (le_refl (q+r))
  rw [← inf_add, show p ⊓ q = 0 from d, zero_add] at h
  exact (le_inf inf_le_left h).trans e.le

theorem cut_le (h : 0 ≤ p) : cut B i p ≤ B :=
  sub_le_self _ (Finsupp.single_nonneg.mpr h)

theorem cut_mono (h : B ≤ C) : cut B i p ≤ cut C i p :=
  sub_le_sub_right h _

theorem cut_anti (h : p ≤ q) : cut B i q ≤ cut B i p := by
  apply sub_le_sub_left
  rw [← sub_nonneg, ← Finsupp.single_sub, Finsupp.single_nonneg]
  exact sub_nonneg.mpr h

theorem cut_trace (le : B ≤ C) (d : Apart (C i - B i) p) :
    B ⊓ cut C i p = cut B i p := by
  ext j
  rw [Finsupp.inf_apply]
  by_cases e : i = j
  · subst j
    rw [cut_at, cut_at]
    conv_lhs => lhs; rw [← sub_sub_cancel (C i) (B i)]
    rw [← sub_sup, d.join, sub_add_eq_sub_sub, sub_sub_cancel]
  · rw [cut_away e, cut_away e, inf_eq_left.mpr (le j)]

theorem cut_split (d : Apart p q) :
    cut B i p ⊓ cut B i q = cut B i (p+q) := by
  rw [cut_add]
  apply cut_trace (cut_le d.left)
  rwa [cut_at, sub_sub_cancel]

theorem cut_trace' (le : B ≤ C) (eq : B i = C i) (hp : 0 ≤ p) :
    B ⊓ cut C i p = cut B i p := by
  apply cut_trace le
  rw [eq, sub_self]
  exact apart_zero hp

theorem cut_pair (ne : i ≠ j) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    cut B i p ⊓ cut B j q = cut (cut B i p) j q :=
  cut_trace' (cut_le hp) (cut_away ne) hq

class Flowing (P : Type*) [AddCommGroup P] [Fuel P] [Lattice P] : Prop where
  money {p : P} : 0 ≤ p → 0 ≤ mass p
  split {p : P} : 0 ≤ p → ∀ {r}, 0 ≤ r → r ≤ mass p → ∃ q, 0 ≤ q ∧ q ≤ p ∧ mass q = r
  fresh {p : P} : 0 ≤ p → ∀ {r}, 0 ≤ r → ∃ q, Apart p q ∧ mass q = r

export Flowing (money fresh)

variable [Fuel P] [Flowing P]

theorem mass_le (h : p ≤ q) : mass p ≤ mass q := by
  rw [← sub_nonneg, ← map_sub]
  exact money (sub_nonneg.mpr h)

theorem Weight.w_mono (t : Weight) (h : B ≤ C) :
    (t.atBox B).w i ≤ (t.atBox C).w i :=
  add_le_add (le_refl (t.w i)) (mass_le (h i))

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
