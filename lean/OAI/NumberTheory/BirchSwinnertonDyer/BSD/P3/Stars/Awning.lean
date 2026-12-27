module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Window.Plateau

/-!
# Plateau windows

The bar records core (the closed plateau interval) and height;
the rim is the taper width at each end.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

structure Awning extends Bar where
  rim : ℝ
  rim_pos : 0 < rim

namespace Awning

variable (a : Awning)

def window : Window where
  toFun t := a.height * Window.plateau a.lo a.hi a.rim t
  nonneg' _ := mul_nonneg a.pos.le (Window.nonneg _ _)
  smooth' := contDiff_const.mul (Window.smooth _)
  compact' := (Window.compact _).mul_left (f:=fun _ => a.height)

lemma apply (t) : a.window t = a.height * Window.plateau a.lo a.hi a.rim t := rfl

lemma core {t} (h : t ∈ Set.Icc a.lo a.hi) : a.window t = a.height := by
  rw [apply, Window.plateau_one a.rim_pos h, mul_one]

lemma bound (t) : a.window t ≤ a.height :=
  mul_le_of_le_one_right a.pos.le (Window.plateau_le_one ..)

lemma pos_iff {t} : 0 < a.window t ↔ t ∈ Set.Ioo (a.lo-a.rim) (a.hi+a.rim) := by
  rw [apply, mul_pos_iff_of_pos_left a.pos, Window.plateau_pos a.rim_pos]

def span := a.hi - a.lo + 2*a.rim

variable (G : Type)

lemma short {ℓ} (h : a.span < ℓ) : ShortWind ℓ (fun _ : G => a.window) :=
  ⟨_,_, by convert h using 1; unfold span; ring,
    fun _ _ ht => Set.Ioo_subset_Icc_self (a.pos_iff.mp ht)⟩


lemma super {ℓ bw} (h : a.span < ℓ) (k : bw < a.area) :
    Super ℓ bw (fun _ : G => a.window) :=
  ⟨a.short G h, a.toBar, ⟨by unfold span at h; linarith [a.rim_pos], k⟩,
    fun _ _ ht => (a.core (Set.Ioo_subset_Icc_self ht)).ge⟩

open Real

/-- Simultaneous lower bound: one window gives a left-side constraint,
another gives a right-side constraint. -/
lemma min_le (b c : Awning)
    (br : b.rim = a.rim) (cr : c.rim = a.rim)
    (bh : b.height ≤ a.height) (ch : c.height ≤ a.height)
    (left : a.lo ≤ b.lo) (right : c.hi ≤ a.hi)
    (t) : min (b.window t) (c.window t) ≤ a.window t := by
  rcases le_total t a.hi with h|h
  · apply (min_le_left _ _).trans
    rw [apply, apply]
    refine mul_le_mul bh ?_ (Window.nonneg _ _) a.pos.le
    rw [br, Window.plateau_apply a.rim_pos, Window.plateau_apply a.rim_pos]
    refine mul_le_mul (smoothTransition.monotone ?_) ?_
      (smoothTransition.nonneg _) (smoothTransition.nonneg _)
    · gcongr; exact a.rim_pos.le
    · have k : 1 ≤ (a.hi + a.rim - t) / a.rim := by rw [le_div_iff₀ a.rim_pos]; linarith
      rw [smoothTransition.one_of_one_le k]
      exact smoothTransition.le_one _
  · apply (min_le_right _ _).trans
    rw [apply, apply]
    refine mul_le_mul ch ?_ (Window.nonneg _ _) a.pos.le
    rw [cr, Window.plateau_apply a.rim_pos, Window.plateau_apply a.rim_pos]
    refine mul_le_mul ?_ (smoothTransition.monotone ?_)
      (smoothTransition.nonneg _) (smoothTransition.nonneg _)
    · have k : 1 ≤ (t - (a.lo-a.rim)) / a.rim := by rw [le_div_iff₀ a.rim_pos]; linarith [a.lt]
      rw [smoothTransition.one_of_one_le k]
      exact smoothTransition.le_one _
    · gcongr; exact a.rim_pos.le

lemma mono (b : Awning)
    (r : a.rim = b.rim) (h : a.height ≤ b.height)
    (l : b.lo ≤ a.lo) (u : a.hi ≤ b.hi) :
    a.window ≤ b.window := by
  intro t
  simpa only [min_self] using b.min_le a a r r h h l u t

/-- Window for the overlap of two translates. -/
def overlap (x y : ℝ) (h : y-x < a.hi-a.lo) : Awning :=
  { a with lo := a.lo + y, hi := a.hi + x, lt := by linarith }

/-- Translate a window. -/
def slide (x : ℝ) : Awning := a.overlap x x (by linarith [a.lt])

@[simp] lemma overlap_lo (x y h) : (a.overlap x y h).lo = a.lo + y := rfl
@[simp] lemma overlap_hi (x y h) : (a.overlap x y h).hi = a.hi + x := rfl
@[simp] lemma overlap_rim (x y h) : (a.overlap x y h).rim = a.rim := rfl
@[simp] lemma overlap_height (x y h) : (a.overlap x y h).height = a.height := rfl
@[simp] lemma slide_lo (x) : (a.slide x).lo = a.lo + x := rfl
@[simp] lemma slide_hi (x) : (a.slide x).hi = a.hi + x := rfl
@[simp] lemma slide_rim (x) : (a.slide x).rim = a.rim := rfl
@[simp] lemma slide_height (x) : (a.slide x).height = a.height := rfl

lemma min_slide {x y z} (l : x ≤ y) (u : y ≤ z) (t) :
    min ((a.slide x).window t) ((a.slide z).window t) ≤ (a.slide y).window t := by
  rw [min_comm]
  exact min_le (a.slide y) (a.slide z) (a.slide x) rfl rfl le_rfl le_rfl (by simpa) (by simpa) t

lemma overlap_apply {x y} (l : x ≤ y) (h) (t) :
    (a.overlap x y h).window t = min ((a.slide x).window t) ((a.slide y).window t) := by
  apply le_antisymm
  · apply le_min
    · exact mono (a.overlap x y h) (a.slide x) rfl le_rfl (by simpa) le_rfl t
    · exact mono (a.overlap x y h) (a.slide y) rfl le_rfl le_rfl (by simpa) t
  · rw [min_comm]
    exact min_le (a.overlap x y h) (a.slide y) (a.slide x) rfl rfl le_rfl le_rfl le_rfl le_rfl t

lemma slide_apply (x t) : (a.slide x).window t = a.window (t-x) := by
  simp only [apply, slide_height, slide_lo, slide_hi, slide_rim, Window.plateau_apply a.rim_pos]
  ring_nf

end Awning
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
