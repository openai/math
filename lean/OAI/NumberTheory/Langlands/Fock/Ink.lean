module

public import OAI.NumberTheory.Langlands.Fock.Weight
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Order.Group.Abs

/-!
Bookkeeping on grade profiles.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Fock

abbrev Ink := Grade → ℝ

def spike (u : Grade) (a : ℝ) : Ink := fun v => if v = u then a else 0

variable {u v w : Grade} {a b : ℝ}

@[simp] lemma spike_here (u a) : spike u a u = a := ite_eq_left rfl
lemma spike_there (ne : v ≠ u) (a) : spike u a v = 0 := ite_eq_right ne

@[simp] lemma spike_zero (u) : spike u 0 = 0 := by funext; simp [spike]

lemma spike_add (u a b) : spike u (a+b) = spike u a + spike u b := by
  funext; simp only [Pi.add_apply, spike]; split <;> simp

lemma spike_neg (u a) : spike u (-a) = -spike u a := by
  funext; simp only [Pi.neg_apply, spike]; split <;> simp

lemma smul_spike (u a b) : a • spike u b = spike u (a*b) := by
  funext; simp only [Pi.smul_apply, smul_eq_mul, spike]; split <;> simp

lemma spike_mono (u) (h : a ≤ b) : spike u a ≤ spike u b := by
  intro w; simp only [spike]; split
  exact h
  exact le_rfl

lemma spike_nonneg (u) (h : 0 ≤ a) : 0 ≤ spike u a :=
  (spike_zero u).symm.trans_le (spike_mono u h)

lemma abs_spike (u a) : |spike u a| = spike u |a| := by
  funext v
  change |spike u a v| = _
  simp only [spike]
  split <;> simp

@[simp] lemma zero_conv (x : Ink) : conv 0 x = 0 := by funext; simp [conv]
@[simp] lemma conv_zero (x : Ink) : conv x 0 = 0 := by funext; simp [conv]
lemma add_conv (x y z : Ink) : conv (x+y) z = conv x z + conv y z := by
  funext; simp [conv, add_mul, Finset.sum_add_distrib]
lemma conv_add (x y z : Ink) : conv x (y+z) = conv x y + conv x z := by
  funext; simp [conv, mul_add, Finset.sum_add_distrib]

lemma spike_conv_apply (p : Cut u v w) (a) (x : Ink) :
    conv (spike u a) x w = a * x v := by
  rw [conv, Fintype.sum_eq_single p.parts]
  · change spike u a u * x v = _
    rw [spike_here]
  intro c ne
  rw [spike_there (fun e : c.l = u => ne (Cuts.ext e)), zero_mul]

lemma spike_conv_vanish (h : ¬ Cut u v w) (a b) :
    conv (spike u a) (spike v b) w = 0 := by
  unfold conv
  refine Finset.sum_eq_zero (fun c _ => ?_)
  by_cases e : c.l = u
  · subst u
    have ne : c.r ≠ v := fun e => h (e ▸ c.cut)
    rw [spike_there ne, mul_zero]
  rw [spike_there e, zero_mul]

lemma spike_conv (p : Cut u v w) (a b) :
    conv (spike u a) (spike v b) = spike w (a*b) := by
  funext t
  by_cases e : t = w
  · subst t; rw [spike_conv_apply p, spike_here, spike_here]
  rw [spike_there e, spike_conv_vanish (fun q => e (Cut.unique q p))]

lemma spike_conv_dead (h : ∀ w, ¬ Cut u v w) (a b) :
    conv (spike u a) (spike v b) = 0 :=
  funext fun t => spike_conv_vanish (h t) a b

lemma spike_conv_one (x : Ink) :
    conv (spike ∅ 1) x = x :=
  funext fun t => (spike_conv_apply (.lunit t) 1 x).trans (one_mul _)

lemma conv_spike_one (x : Ink) :
    conv x (spike ∅ 1) = x := by
  funext t
  rw [conv, Fintype.sum_eq_single (Cut.runit t).parts]
  · change x t * spike ∅ 1 ∅ = _
    rw [spike_here, mul_one]
  intro c ne
  have : c.r ≠ ∅ := by
    intro e
    apply ne
    apply Cuts.ext
    change c.l = t
    simpa [e] using c.cut.eq_union.symm
  rw [spike_there this, mul_zero]

variable {I : Type}

/-- The profile supported on an embedded family, with constant value. -/
def flash (e : I ↪ Grade) (a : ℝ) : Ink := by
  classical
  exact (Set.range e).indicator (fun _ => a)

lemma flash_on (e : I ↪ Grade) (a i) : flash e a (e i) = a := by simp [flash]
lemma flash_off {e : I ↪ Grade} (h : u ∉ Set.range e) (a) : flash e a u = 0 := by
  simp [flash, h]
lemma flash_bound (e : I ↪ Grade) (a v) : |flash e a v| ≤ |a| := by
  by_cases h : v ∈ Set.range e
  · obtain ⟨i,rfl⟩ := h
    rw [flash_on]
  rw [flash_off h, abs_zero]
  exact abs_nonneg _

lemma sum_spike [Fintype I] (e : I ↪ Grade) (a) :
    ∑ i, spike (e i) a = flash e a := by
  funext u
  rw [Finset.sum_apply]
  by_cases h : u ∈ Set.range e
  · obtain ⟨i,rfl⟩ := h
    rw [Fintype.sum_eq_single i, flash_on, spike_here]
    exact fun j n => spike_there (fun h => n (e.injective h.symm)) _
  rw [flash_off h]
  exact Finset.sum_eq_zero (fun i _ => spike_there (fun p => h ⟨i,p.symm⟩) _)

def ltLane (n) : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
abbrev rayL (n) := (ltLane n).trans Lane.left
abbrev rayR (n) := (ltLane n).trans Lane.right
abbrev rayB (n) := ((ltLane n).prodMap (ltLane n)).trans Lane.both

end OAI.NumberTheory.Langlands.Fock
