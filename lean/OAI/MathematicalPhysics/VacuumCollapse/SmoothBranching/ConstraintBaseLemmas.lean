module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SobolevFourier

/-!
# Linear operations on data balls
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

public section

/-! We start with versions of some single-field lemmas stated in function syntax,
convenient for rewriting with algebraic identities. -/

namespace PDE.HBall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m : ℕ} {f g : V 3 → E} {a b : ℝ}

theorem zero' : HBall m (0 : V 3 → E) 0 := zero

theorem add' (hf : HBall m f a) (hg : HBall m g b) : HBall m (f + g) (a + b) :=
  hf.add hg

theorem sub' (hf : HBall m f a) (hg : HBall m g b) : HBall m (f - g) (a + b) :=
  hf.sub hg

theorem neg' (hf : HBall m f a) : HBall m (-f) a := hf.neg

theorem smul' (hf : HBall m f a) (c : ℝ) : HBall m (c • f) (|c| * a) :=
  hf.smul c

theorem sum' {ι : Type*} {f : ι → V 3 → E} {r : ι → ℝ} {s : Finset ι}
    (h : ∀ i ∈ s, HBall m (f i) (r i)) :
    HBall m (∑ i ∈ s, f i) (∑ i ∈ s, r i) := by
  have he : (∑ i ∈ s, f i) = fun x => ∑ i ∈ s, f i x := by
    funext x
    exact Finset.sum_apply x s f
  rw [he]
  exact sum h

theorem zero_of_nonneg (ha : 0 ≤ a) : HBall m (0 : V 3 → E) a :=
  zero'.mono ha

theorem sub_swap (h : HBall m (f - g) a) : HBall m (g - f) a :=
  neg_sub f g ▸ h.neg'

theorem of_sub_right (h : HBall m (f - g) a) (hg : HBall m g b) :
    HBall m f (a + b) :=
  sub_add_cancel f g ▸ h.add' hg

theorem sub_trans {k : V 3 → E} (h : HBall m (f - g) a) (h' : HBall m (g - k) b) :
    HBall m (f - k) (a + b) :=
  sub_add_sub_cancel f g k ▸ h.add' h'

end PDE.HBall

namespace Constraint.PairBall

open PDE
open scoped Matrix.Norms.Elementwise

variable {m : ℕ} {v w z : Pair} {a b : ℝ}

/-- Dropping to isotropic order m. -/
theorem both (h : PairBall m v a) : HBall m v a :=
  (h.1.lower (Nat.le_succ m)).prodMk_same h.2

theorem of_both (h : HBall (m + 1) v a) : PairBall m v a :=
  ⟨h.fst, h.snd.lower (Nat.le_succ m)⟩

theorem eq_zero (h : PairBall m v 0) : v = 0 := h.both.eq_zero

theorem zero : PairBall m 0 0 := ⟨HBall.zero, HBall.zero⟩

theorem zero_of_nonneg (ha : 0 ≤ a) : PairBall m 0 a := zero.mono ha

theorem add (hv : PairBall m v a) (hw : PairBall m w b) : PairBall m (v + w) (a + b) :=
  ⟨hv.1.add hw.1, hv.2.add hw.2⟩

theorem sub (hv : PairBall m v a) (hw : PairBall m w b) : PairBall m (v - w) (a + b) :=
  ⟨hv.1.sub hw.1, hv.2.sub hw.2⟩

theorem neg (hv : PairBall m v a) : PairBall m (-v) a :=
  ⟨hv.1.neg, hv.2.neg⟩

theorem smul (hv : PairBall m v a) (c : ℝ) : PairBall m (c • v) (|c| * a) :=
  ⟨hv.1.smul c, hv.2.smul c⟩

theorem sum {ι : Type*} {g : ι → Pair} {r : ι → ℝ} {s : Finset ι}
    (h : ∀ i ∈ s, PairBall m (g i) (r i)) :
    PairBall m (∑ i ∈ s, g i) (∑ i ∈ s, r i) := by
  rw [PairBall, fst_sum, snd_sum]
  exact ⟨HBall.sum' fun i hi => (h i hi).1, HBall.sum' fun i hi => (h i hi).2⟩

theorem sub_swap (h : PairBall m (v - w) a) : PairBall m (w - v) a :=
  neg_sub v w ▸ h.neg

theorem of_sub_right (h : PairBall m (v - w) a) (hw : PairBall m w b) :
    PairBall m v (a + b) :=
  sub_add_cancel v w ▸ h.add hw

theorem sub_trans (h : PairBall m (v - w) a) (h' : PairBall m (w - z) b) :
    PairBall m (v - z) (a + b) :=
  sub_add_sub_cancel v w z ▸ h.add h'

end Constraint.PairBall

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
