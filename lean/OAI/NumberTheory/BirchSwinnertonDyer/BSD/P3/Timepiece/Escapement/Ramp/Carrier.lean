module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp.Ground
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Energy
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.End

/-!
# Carriers

A carrier is the coordinates on a window system at a chart pair, expressed via
the maps in both directions. It is enough to give just length/exactness and
one matrix-coefficient equation. The resulting identification with the finite
part of the series array in the rectangle (including partial cells) is in the
coordinates module.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Timepiece.Escapement.Ramp
open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat BSDSpec.Timepiece.Comb
open scoped Classical

variable {A : Type*} [Ring A] {G : Grid A}

/-- A condition on the support ring, to promote intertwining to membership. -/
def Caged (P : G.Pair) : Prop :=
  ∃ S : Set A, G.reg (Finset.univ.map P.axis) = Subring.centralizer S

/-- Cell projection to a window, in exponent coordinates. -/
def Quad.patch (R : Quad) (P : G.Pair) (m : Bool → ℤ) : A :=
  (P.track false).part (m false) R.x.lo R.x.hi *
    (P.track true).part (m true) R.y.lo R.y.hi

variable {C : Type*} [Category* C] [Abelian C] [Length C] {W : C}

/-- A carrier at an ordered pair on an exact window system. -/
structure Carrier {G : Grid (End W)} (P : G.Pair) (V : WSys C) where
  exact : V.Exact (density len P)
  send (R : Quad) (m : Bool → ℤ) : W ⟶ V.obj R
  read (R : Quad) (m : Bool → ℤ) : V.obj R ⟶ W
  eqn {R S : Quad} (h : S ≤ R) (m n : Bool → ℤ) :
    send R m ≫ V.arr h ≫ read S n =
      if m = n then (R.patch P m).coeHom ≫ (S.patch P n).coeHom else 0

end BSD.P3.Timepiece.Escapement.Ramp

/-!
# Elementary window geometry

Orientation and sufficiently large windows, also after relabeling.
-/


namespace BSD.P3.Timepiece.Escapement.Ramp

open Filter

namespace Seg

def div (s : Seg) (x : ℝ) (hx : 0 < x) : Seg :=
  ⟨s.lo / x, s.hi / x, div_le_div_of_nonneg_right s.le hx.le⟩

def scale (s : Seg) (x : ℝ) (hx : 0 < x) : Seg :=
  ⟨x * s.lo, x * s.hi, mul_le_mul_of_nonneg_left s.le hx.le⟩

@[simp] lemma div_lo (s : Seg) (x hx) : (s.div x hx).lo = s.lo / x := rfl
@[simp] lemma div_hi (s : Seg) (x hx) : (s.div x hx).hi = s.hi / x := rfl
@[simp] lemma scale_lo (s : Seg) (x hx) : (s.scale x hx).lo = x * s.lo := rfl
@[simp] lemma scale_hi (s : Seg) (x hx) : (s.scale x hx).hi = x * s.hi := rfl
@[simp] lemma div_w (s : Seg) (x hx) : (s.div x hx).w = s.w / x := by simp [w, sub_div]
@[simp] lemma scale_w (s : Seg) (x hx) : (s.scale x hx).w = x * s.w := by simp [w, mul_sub]

@[simp] lemma div_scale (s : Seg) (x hx) : (s.div x hx).scale x hx = s := by
  ext <;> simp [mul_div_cancel₀ _ hx.ne']

@[simp] lemma scale_div (s : Seg) (x hx) : (s.scale x hx).div x hx = s := by
  ext <;> simp [hx.ne']

lemma div_mono (x hx) : Monotone (fun s ↦ div s x hx) := fun _ _ h ↦
  ⟨div_le_div_of_nonneg_right h.1 hx.le, div_le_div_of_nonneg_right h.2 hx.le⟩

lemma scale_mono (x hx) : Monotone (fun s ↦ scale s x hx) := fun _ _ h ↦
  ⟨mul_le_mul_of_nonneg_left h.1 hx.le, mul_le_mul_of_nonneg_left h.2 hx.le⟩

end Seg

namespace Quad

def ax (R : Quad) : Bool → Seg
  | false => R.x
  | true => R.y

@[simp] lemma ax_false (R : Quad) : R.ax false = R.x := rfl
@[simp] lemma ax_true (R : Quad) : R.ax true = R.y := rfl

def lo (R : Quad) (i : Bool) := (R.ax i).lo
def hi (R : Quad) (i : Bool) := (R.ax i).hi

@[simp] lemma lo_false (R : Quad) : R.lo false = R.x.lo := rfl
@[simp] lemma lo_true (R : Quad) : R.lo true = R.y.lo := rfl
@[simp] lemma hi_false (R : Quad) : R.hi false = R.x.hi := rfl
@[simp] lemma hi_true (R : Quad) : R.hi true = R.y.hi := rfl

lemma ax_mono {R S : Quad} (h : R ≤ S) (i : Bool) : R.ax i ≤ S.ax i := by
  cases i
  · exact h.1
  · exact h.2

lemma le_iff_corners {R S : Quad} : R ≤ S ↔ R.lo ≤ S.lo ∧ R.hi ≤ S.hi :=
  ⟨fun h ↦ ⟨fun i ↦ (ax_mono h i).1, fun i ↦ (ax_mono h i).2⟩,
    fun h ↦ ⟨⟨h.1 false, h.2 false⟩, ⟨h.1 true, h.2 true⟩⟩⟩

lemma pre_of_corners {R S : Quad} (a : R.lo = S.lo) (b : R.hi ≤ S.hi) :
    R.Pre S :=
  ⟨⟨congrFun a false, b false⟩, ⟨congrFun a true, b true⟩⟩

/-- High windows reaching all of the potential low-total triangle at level `t` from
their starting corner. -/
def Tria (R : Quad) (t : ℝ) : Prop :=
  ∀ i, t ≤ R.hi i + R.lo (!i)

/-- Tall enough along axis `i` for width `r`. -/
def Long (R : Quad) (i : Bool) (r : ℝ) : Prop :=
  (R.ax (!i)).w + r < (R.ax i).w

@[simp] lemma long_true (R : Quad) (r : ℝ) : R.Long true r = R.Tall r := rfl
@[simp] lemma long_false (R : Quad) (r : ℝ) : R.Long false r = R.swap.Tall r := rfl

/-- Can always take the cutoffs high enough and if desired with a specified aspect. -/
theorem exists_long (a b : Bool → ℝ) (t : ℝ) (i : Bool) (r : ℝ) :
    ∃ R : Quad, R.lo = a ∧ b ≤ R.hi ∧ R.Tria t ∧ R.Long i r := by
  let c j := max (max (a j) (b j)) (t - a (!j))
  obtain ⟨d, hdc, hdl⟩ : ∃ d : Bool → ℝ, c ≤ d ∧ d (!i) - a (!i) + r < d i - a i := by
    obtain ⟨e, he⟩ := exists_gt (max (c i) (c (!i) - a (!i) + r + a i))
    refine ⟨fun j ↦ if j = i then e else c j, fun j ↦ ?_, ?_⟩
    · dsimp
      split
      · subst j; exact le_of_lt (lt_of_le_of_lt (le_max_left ..) he)
      · exact le_rfl
    · simpa using lt_sub_iff_add_lt.mpr (lt_of_le_of_lt (le_max_right ..) he)
  have hc (j) : max (max (a j) (b j)) (t - a (!j)) ≤ d j := hdc j
  simp only [max_le_iff, sub_le_iff_le_add] at hc
  let s (j) : Seg := ⟨a j, d j, (hc j).1.1⟩
  let R : Quad := ⟨s false, s true⟩
  have ha : R.lo = a := funext fun j ↦ by cases j <;> rfl
  have hd : R.hi = d := funext fun j ↦ by cases j <;> rfl
  refine ⟨R, ha, hd.symm ▸ fun j ↦ (hc j).1.2, fun j ↦ ?_, ?_⟩
  · rw [hd, ha]
    exact (hc j).2
  · change R.hi (!i) - R.lo (!i) + r < R.hi i - R.lo i
    rw [hd, ha]; exact hdl

theorem exists_tria (a b : Bool → ℝ) (t : ℝ) :
    ∃ R : Quad, R.lo = a ∧ b ≤ R.hi ∧ R.Tria t := by
  obtain ⟨R, ha, hb, ht, _⟩ := exists_long a b t true 0
  exact ⟨R, ha, hb, ht⟩

def scale (R : Quad) (x : ℝ) (hx : 0 < x) : Quad :=
  ⟨R.x.scale x hx, R.y.scale x hx⟩

@[simp] lemma scale_ax (R : Quad) (x hx i) :
    (R.scale x hx).ax i = (R.ax i).scale x hx := by cases i <;> rfl

/-- Geometric guard for computing output cell `k` from input cell `j`, for a slot of
width `r` and output band `i [a,a + r)`, loss allowance `δ`. Here `c` gives cell sizes. -/
structure Lens (R : Quad) (c : Bool → ℝ) (j k : Bool → ℤ)
    (i : Bool) (a r δ : ℝ) : Prop where
  inputLo : ∀ h, R.lo h ≤ j h * c h
  inputHi : ∀ h, ((j h : ℝ) + 1) * c h ≤ R.hi h
  outputLo : ∀ h, R.lo h ≤ k h * c h
  outputHi : ∀ h, ((k h : ℝ) + 1) * c h ≤ R.hi h
  bandLo : R.lo i ≤ a
  bandHi : a + r ≤ R.hi i
  floor : R.lo (!i) ≤ (∑ h, j h * c h) - δ - (a + r)
  tria : R.Tria ((∑ h, ((k h : ℝ) + 1) * c h) + δ)

theorem eventually_tria (t) : ∀ᶠ R in huge, R.Tria t := by
  filter_upwards [eventually_extent t] with R h
  obtain ⟨-, h₁, h₂⟩ := le_extent.mp h
  intro i
  cases i
  · exact h₁
  · rw [add_comm]
    exact h₂

theorem eventually_lo (i) (x : ℝ) : ∀ᶠ R in huge, R.lo i ≤ x := by
  filter_upwards [eventually_extent (-x)] with R h
  obtain ⟨⟨h₁, h₂⟩, -⟩ := le_extent.mp h
  cases i
  · exact neg_le_neg_iff.mp h₁
  · exact neg_le_neg_iff.mp h₂

theorem eventually_hi (i) (x : ℝ) : ∀ᶠ R in huge, x ≤ R.hi i := by
  filter_upwards [eventually_tria x, eventually_lo (!i) 0] with R h g
  exact (h i).trans (add_le_of_nonpos_right g)

theorem eventually_lo_le (a : Bool → ℝ) : ∀ᶠ R in huge, R.lo ≤ a :=
  eventually_all.mpr (fun i ↦ eventually_lo i (a i))

theorem eventually_le_hi (a : Bool → ℝ) : ∀ᶠ R in huge, a ≤ R.hi :=
  eventually_all.mpr (fun i ↦ eventually_hi i (a i))

theorem eventually_lens (c j k i a r δ) : ∀ᶠ R in huge, R.Lens c j k i a r δ := by
  filter_upwards [eventually_lo_le (fun h ↦ j h * c h),
    eventually_le_hi (fun h ↦ ((j h : ℝ) + 1) * c h),
    eventually_lo_le (fun h ↦ k h * c h),
    eventually_le_hi (fun h ↦ ((k h : ℝ) + 1) * c h), eventually_lo i a, eventually_hi i (a + r),
    eventually_lo (!i) ((∑ h, j h * c h) - δ - (a + r)),
    eventually_tria ((∑ h, ((k h : ℝ) + 1) * c h) + δ)] with R h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩

@[simp] lemma scale_x (R : Quad) (x hx) : (R.scale x hx).x = R.x.scale x hx := rfl
@[simp] lemma scale_y (R : Quad) (x hx) : (R.scale x hx).y = R.y.scale x hx := rfl

@[simp] lemma extent_scale (R : Quad) (x hx) : (R.scale x hx).extent = x * R.extent := by
  simp [extent, mul_add, mul_min_of_nonneg _ _ hx.le]

theorem tendsto_scale (x hx) : Tendsto (fun R : Quad ↦ R.scale x hx) huge huge := by
  rw [huge, tendsto_comap_iff, tendsto_atTop]
  intro b
  filter_upwards [eventually_extent (b / x)] with R h
  rw [Function.comp_apply, extent_scale]
  exact (div_le_iff₀' hx).mp h

end Quad

end BSD.P3.Timepiece.Escapement.Ramp

end OAI.NumberTheory.BirchSwinnertonDyer
