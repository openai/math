module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank

/-!
# Window systems
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits Filter
open BSD.SharedCat

/-- A window on one axis (think half-open). The order is **not** by inclusion:
both endpoints move to the right. -/
@[ext]
structure Seg where
  lo : ℝ
  hi : ℝ
  le : lo ≤ hi

namespace Seg

def w (X : Seg) : ℝ := X.hi - X.lo

instance : PartialOrder Seg where
  le X Y := X.lo ≤ Y.lo ∧ X.hi ≤ Y.hi
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1, h.2.trans k.2⟩
  le_antisymm _ _ h k := Seg.ext (h.1.antisymm k.1) (h.2.antisymm k.2)

def In (X Y : Seg) : Prop := Y.lo ≤ X.lo ∧ X.hi ≤ Y.hi
def Pre (X Y : Seg) : Prop := X.lo = Y.lo ∧ X.hi ≤ Y.hi
def Suf (X Y : Seg) : Prop := Y.lo ≤ X.lo ∧ X.hi = Y.hi

lemma w_nonneg (X : Seg) : 0 ≤ X.w := sub_nonneg.mpr X.le

variable {X Y Z : Seg}

lemma le_iff : X ≤ Y ↔ X.lo ≤ Y.lo ∧ X.hi ≤ Y.hi := .rfl

@[refl] lemma In.refl (X : Seg) : X.In X := ⟨le_rfl, le_rfl⟩
lemma In.trans (h : X.In Y) (k : Y.In Z) : X.In Z := ⟨k.1.trans h.1, h.2.trans k.2⟩
lemma In.w_le (h : X.In Y) : X.w ≤ Y.w := sub_le_sub h.2 h.1

@[refl] lemma Pre.refl (X : Seg) : X.Pre X := ⟨rfl, le_rfl⟩
lemma Pre.trans (h : X.Pre Y) (k : Y.Pre Z) : X.Pre Z := ⟨h.1.trans k.1, h.2.trans k.2⟩
lemma Pre.le (h : X.Pre Y) : X ≤ Y := ⟨h.1.le, h.2⟩
lemma Pre.inside (h : X.Pre Y) : X.In Y := ⟨h.1.ge, h.2⟩

@[refl] lemma Suf.refl (X : Seg) : X.Suf X := ⟨le_rfl, rfl⟩
lemma Suf.trans (h : X.Suf Y) (k : Y.Suf Z) : X.Suf Z := ⟨k.1.trans h.1, h.2.trans k.2⟩
lemma Suf.le (h : X.Suf Y) : Y ≤ X := ⟨h.1, h.2.ge⟩
lemma Suf.inside (h : X.Suf Y) : X.In Y := ⟨h.1, h.2.le⟩

end Seg

/-- Two-axis window. -/
@[ext]
structure Quad where
  x : Seg
  y : Seg

namespace Quad

instance : PartialOrder Quad where
  le R S := R.x ≤ S.x ∧ R.y ≤ S.y
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1, h.2.trans k.2⟩
  le_antisymm _ _ h k := Quad.ext (h.1.antisymm k.1) (h.2.antisymm k.2)

def In (R S : Quad) : Prop := R.x.In S.x ∧ R.y.In S.y
def Pre (R S : Quad) : Prop := R.x.Pre S.x ∧ R.y.Pre S.y
def Suf (R S : Quad) : Prop := R.x.Suf S.x ∧ R.y.Suf S.y
def swap (R : Quad) : Quad := ⟨R.y, R.x⟩

variable {R S T : Quad}

@[simp] lemma swap_x (R : Quad) : R.swap.x = R.y := rfl
@[simp] lemma swap_y (R : Quad) : R.swap.y = R.x := rfl
@[simp] lemma swap_swap (R : Quad) : R.swap.swap = R := rfl
lemma le_iff : R ≤ S ↔ R.x ≤ S.x ∧ R.y ≤ S.y := .rfl
lemma swap_le_swap (h : R ≤ S) : R.swap ≤ S.swap := ⟨h.2, h.1⟩

@[refl] lemma In.refl (R : Quad) : R.In R := ⟨.refl _, .refl _⟩
lemma In.trans (h : R.In S) (k : S.In T) : R.In T := ⟨h.1.trans k.1, h.2.trans k.2⟩
lemma In.swap (h : R.In S) : R.swap.In S.swap := ⟨h.2, h.1⟩

@[refl] lemma Pre.refl (R : Quad) : R.Pre R := ⟨.refl _, .refl _⟩
lemma Pre.trans (h : R.Pre S) (k : S.Pre T) : R.Pre T := ⟨h.1.trans k.1, h.2.trans k.2⟩
lemma Pre.le (h : R.Pre S) : R ≤ S := ⟨h.1.le, h.2.le⟩
lemma Pre.inside (h : R.Pre S) : R.In S := ⟨h.1.inside, h.2.inside⟩
lemma Pre.swap (h : R.Pre S) : R.swap.Pre S.swap := ⟨h.2, h.1⟩

@[refl] lemma Suf.refl (R : Quad) : R.Suf R := ⟨.refl _, .refl _⟩
lemma Suf.trans (h : R.Suf S) (k : S.Suf T) : R.Suf T := ⟨h.1.trans k.1, h.2.trans k.2⟩
lemma Suf.le (h : R.Suf S) : S ≤ R := ⟨h.1.le, h.2.le⟩
lemma Suf.inside (h : R.Suf S) : R.In S := ⟨h.1.inside, h.2.inside⟩
lemma Suf.swap (h : R.Suf S) : R.swap.Suf S.swap := ⟨h.2, h.1⟩

section
variable {X Y : Seg} (Z : Seg)

lemma leX (h : X ≤ Y) : (⟨X, Z⟩ : Quad) ≤ ⟨Y, Z⟩ := ⟨h, le_rfl⟩
lemma leY (h : X ≤ Y) : (⟨Z, X⟩ : Quad) ≤ ⟨Z, Y⟩ := ⟨le_rfl, h⟩
lemma preX (h : X.Pre Y) : (mk X Z).Pre ⟨Y, Z⟩ := ⟨h, .refl _⟩
lemma preY (h : X.Pre Y) : (mk Z X).Pre ⟨Z, Y⟩ := ⟨.refl _, h⟩
lemma sufX (h : X.Suf Y) : (mk X Z).Suf ⟨Y, Z⟩ := ⟨h, .refl _⟩
lemma sufY (h : X.Suf Y) : (mk Z X).Suf ⟨Z, Y⟩ := ⟨.refl _, h⟩

end

/-! ### Big rectangles -/

def Tall (R : Quad) (r : ℝ) : Prop := R.x.w + r < R.y.w
def Wide (R : Quad) (v : ℝ) : Prop := v < R.x.w ∧ v < R.y.w
def Focus (R : Quad) (w δ t : ℝ) : Prop :=
  R.x.lo + R.y.lo + w ≤ t ∧
  t + δ < R.x.hi + R.y.lo ∧
  t + δ < R.x.lo + R.y.hi

/-- How far negative the axes start and how far out the triangle fits. -/
def extent (R : Quad) : ℝ :=
  min (min (-R.x.lo) (-R.y.lo))
    (min (R.x.hi + R.y.lo) (R.x.lo + R.y.hi))

def huge : Filter Quad := comap extent atTop

lemma Wide.swap {v : ℝ} (h : R.Wide v) : R.swap.Wide v := ⟨h.2, h.1⟩

lemma Focus.wide {w δ t : ℝ} (h : R.Focus w δ t) : R.Wide (w + δ) := by
  obtain ⟨h1, h2, h3⟩ := h
  constructor <;> unfold Seg.w <;> linarith

lemma Focus.swap {w δ t : ℝ} (h : R.Focus w δ t) : R.swap.Focus w δ t := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold Focus
  rw [swap_x, swap_y]
  exact ⟨by linarith, by linarith, by linarith⟩

lemma le_extent {v : ℝ} : v ≤ R.extent ↔
    (v ≤ -R.x.lo ∧ v ≤ -R.y.lo) ∧
    v ≤ R.x.hi + R.y.lo ∧ v ≤ R.x.lo + R.y.hi := by
  simp only [extent, le_min_iff]

@[simp] lemma extent_swap (R : Quad) : R.swap.extent = R.extent := by
  simp only [extent, swap_x, swap_y, add_comm, min_comm]

lemma tendsto_swap : Tendsto swap huge huge := by
  rw [huge, tendsto_comap_iff]
  simpa [Function.comp_def] using (tendsto_comap : Tendsto extent huge atTop)

lemma eventually_extent (v : ℝ) : ∀ᶠ R in huge, v ≤ R.extent :=
  (tendsto_comap : Tendsto extent huge atTop).eventually (eventually_ge_atTop v)

lemma eventually_focus (w δ t : ℝ) : ∀ᶠ R in huge, R.Focus w δ t := by
  filter_upwards [eventually_extent ((w - t) / 2), eventually_extent (t + δ + 1)]
    with R h k
  obtain ⟨⟨hx, hy⟩, -⟩ := le_extent.mp h
  obtain ⟨-, hx', hy'⟩ := le_extent.mp k
  exact ⟨by linarith, by linarith, by linarith⟩

lemma eventually_wide (v : ℝ) : ∀ᶠ R in huge, R.Wide v :=
  (eventually_focus v 0 0).mono fun _ h => add_zero v ▸ h.wide

instance : huge.NeBot := by
  refine comap_neBot fun t ht => ?_
  obtain ⟨a, ha⟩ := mem_atTop_sets.mp ht
  let v := max a 0
  have h0 : 0 ≤ v := le_max_right _ _
  let A : Seg := ⟨-v, 2 * v, by linarith⟩
  refine ⟨⟨A, A⟩, ha _ ((le_max_left a 0).trans ?_)⟩
  rw [le_extent]
  change (v ≤ - -v ∧ v ≤ - -v) ∧ v ≤ 2 * v + -v ∧ v ≤ -v + 2 * v
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

lemma exists_tall (R : Quad) (r : ℝ) :
    ∃ Y, R.y.Pre Y ∧ (mk R.x Y).Tall r := by
  let d := R.y.lo + (R.x.w + r) + 1
  refine ⟨⟨R.y.lo, max R.y.hi d, R.y.le.trans (le_max_left _ _)⟩,
    ⟨rfl, le_max_left _ _⟩, ?_⟩
  change R.x.w + r < max R.y.hi d - R.y.lo
  linarith [le_max_right R.y.hi d]

end Quad

/-! ### Systems -/

/-- A system of objects on two-axis windows, with movement to earlier endpoints. -/
structure WSys (C : Type*) [Category* C] where
  obj : Quad → C
  arr {R S : Quad} : S ≤ R → (obj R ⟶ obj S)
  arr_id (R : Quad) : arr (le_refl R) = 𝟙 _
  arr_comp {R S T : Quad} (h : S ≤ R) (k : T ≤ S) :
    arr h ≫ arr k = arr (k.trans h)

namespace WSys

attribute [simp] WSys.arr_id
attribute [reassoc] WSys.arr_comp

variable {C : Type*} [Category* C]

def swap (W : WSys C) : WSys C where
  obj R := W.obj R.swap
  arr h := W.arr (Quad.swap_le_swap h)
  arr_id _ := W.arr_id _
  arr_comp _ _ := W.arr_comp _ _

lemma swap_obj (W : WSys C) (R : Quad) : W.swap.obj R = W.obj R.swap := rfl
lemma swap_arr (W : WSys C) {R S : Quad} (h : S ≤ R) :
    W.swap.arr h = W.arr (Quad.swap_le_swap h) := rfl

@[simp] lemma swap_swap (W : WSys C) : W.swap.swap = W := rfl

variable [Abelian C] [Length C]

/-- Constant length density, exact axes. For a cut of one axis the suffix–prefix
sequence is then short exact by lengths. -/
structure Exact (W : WSys C) (d : ℝ) : Prop where
  nonneg : 0 ≤ d
  length (R : Quad) : len (W.obj R) = d * R.x.w * R.y.w
  pre {R S : Quad} (h : S.Pre R) : Epi (W.arr h.le)
  suf {R S : Quad} (h : S.Suf R) : Mono (W.arr h.le)

lemma Exact.swap {W : WSys C} {d : ℝ} (h : W.Exact d) : W.swap.Exact d where
  nonneg := h.nonneg
  length R := by rw [swap_obj, h.length, Quad.swap_x, Quad.swap_y, mul_right_comm]
  pre k := h.pre k.swap
  suf k := h.suf k.swap

end WSys

/-! ### Cost bookkeeping -/

section
variable {X : Type*} [Lattice X] [BoundedOrder X] [MetricSpace X] [LengthLattice X]

/-- Colength. -/
abbrev cost (x : X) : ℝ := dirDist ⊤ x

lemma cost_anti : Antitone (cost : X → ℝ) := fun _ _ h => dirDist_mono le_rfl h
lemma cost_nonneg (x : X) : 0 ≤ cost x := dirDist_nonneg _ _
lemma cost_top : cost (⊤ : X) = 0 := dirDist_self _
lemma cost_eq_zero {x : X} : cost x = 0 ↔ x = ⊤ := dirDist_eq_zero.trans top_le_iff

lemma cost_add_size (x : X) : cost x + size x = size (⊤ : X) := by
  rw [cost, dirDist_top_left, sub_add_cancel]

lemma eq_of_cost_le {x y : X} (h : x ≤ y) (le : cost x ≤ cost y) : x = y :=
  eq_of_le_of_size_le h (by linarith [cost_add_size x, cost_add_size y])

lemma dist_eq_cost_sub {x y : X} (h : x ≤ y) : dist x y = cost x - cost y := by
  rw [dist_comm, dist_eq_size_sub h, cost, cost, dirDist_top_left, dirDist_top_left]
  ring

lemma cost_inf_add_cost_sup (x y : X) :
    cost (x ⊓ y) + cost (x ⊔ y) = cost x + cost y := by
  simp only [cost, dirDist_top_left]
  linarith [size_inf_add_size_sup x y]

lemma cost_sup_add_dirDist (x y : X) :
    cost (x ⊔ y) + dirDist x y = cost y := by
  rw [cost, cost, dirDist_top_left, dirDist_top_left, dirDist_eq_size_sup_sub]
  ring

lemma continuous_cost : Continuous (cost : X → ℝ) :=
  continuous_dirDist.comp (continuous_const.prodMk continuous_id)

end

variable {C : Type*} [Category* C] [Abelian C] [Length C] {X Y Z : C}

lemma cost_bot : cost (⊥ : Subobject X) = len X := by simp [cost]

lemma cost_add_pull (f : X ⟶ Y) (T : Subobject Y) :
    cost (imageSubobject f ⊔ T) + cost (T.pull f) = cost T := by
  rw [show cost (T.pull f) = dirDist (imageSubobject f) T from
    by rw [cost, ← dirDist_push, Subobject.push_top], cost_sup_add_dirDist]

lemma cost_pull (f : X ⟶ Y) [Epi f] (T : Subobject Y) : cost (T.pull f) = cost T := by
  simpa [cost] using dirDist_pull_of_epi f ⊤ T

lemma cost_push (f : X ⟶ Y) [Epi f] (S : Subobject X) :
    cost (S.push f) = cost (kernelSubobject f ⊔ S) := by
  rw [← cost_pull f, Subobject.pull_push]

lemma cost_push_le (f : X ⟶ Y) [Epi f] (S : Subobject X) :
    cost (S.push f) ≤ cost S := by
  rw [cost_push]
  exact cost_anti le_sup_right

lemma cost_push_eq_iff (f : X ⟶ Y) [Epi f] (S : Subobject X) :
    cost (S.push f) = cost S ↔ kernelSubobject f ≤ S := by
  rw [cost_push, ← sup_eq_right]
  exact ⟨fun h => (eq_of_cost_le le_sup_right h.ge).symm, congrArg cost⟩

lemma cost_split (f : X ⟶ Y) (g : Y ⟶ Z) [Epi g]
    (h : imageSubobject f = kernelSubobject g) (S : Subobject Y) :
    cost S = cost (S.push g) + cost (S.pull f) := by
  rw [cost_push, ← h, cost_add_pull]

lemma cost_kernel (f : X ⟶ Y) [Epi f] : cost (kernelSubobject f) = len Y := by
  rw [← cost_bot, ← cost_pull f, Subobject.pull_bot]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp
