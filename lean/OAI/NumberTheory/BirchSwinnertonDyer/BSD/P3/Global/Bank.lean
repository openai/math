module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Matrix
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.Algebra.Order.Field


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

open SharedCat Filter
attribute [local instance] Abelian.hasFiniteBiproducts
open scoped ENNReal Topology

/-- Rank and entropy. -/
structure Stats (C : Type*) [Category* C] [Abelian C] where
  rank : Len C ℝ
  e : Mass C
  finite {X : C} : rank X = 0 → e.Finite X
  faithful {X : C} : e.ext X = 0 → IsZero X

variable {C : Type*} [Category* C] [Abelian C]
variable (t : Stats C) {X Y Z V W : C}

namespace Stats

def r : Mass C := .total t.rank

theorem r_eq (X) : t.r X = t.rank X := rfl

theorem fin (X) : t.r.Finite X := Mass.total_finite _ _

theorem small (h : t.r X = 0) : t.e.Finite X := t.finite h

theorem zero (h : t.r X = 0) (e : t.e X = 0) : IsZero X :=
  t.faithful (by rw [← (t.small h).ofReal, e, ENNReal.ofReal_zero])

theorem full_iff (A : Subobject X) : t.r A.quot = 0 ↔ t.r.size A = t.r X := by
  rw [(t.fin X).val_sub A]; constructor <;> intro <;> linarith

end Stats

/--
Height function on cuts in powers of a lattice.
We use coordinates, so a height needs to be available on every array.
Center by changing the height by a multiple of rank so height of
the full array vanishes.
-/
structure Height (V : C) where
  val {ι : Type} [Fintype ι] {X : C} (u : Rows ι X V) (A : Subobject X) : ℝ
  replicate {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ] {X Y : C}
      {u : Rows ι X V} {v : Rows κ Y V} {w : Rows τ X Y} (h : w.Refines u v)
      (A : Subobject Y) :
    val u (w.cut A) = Fintype.card τ * val v A
  grade {ι : Type} [Fintype ι] {X : C} (u : Rows ι X V) (A : Subobject X) :
    ∑ i, val (.unit V) (u.part i A) ≤ val u A
  drop {ι : Type} [Fintype ι] {X : C} (u : Rows ι X V) {A B : Subobject X}
      (h : A ≤ B) (hr : t.r.size A = t.r.size B) :
    val u A = val u B + t.e (A.grade B)
  bot {ι : Type} [Fintype ι] {X : C} (u : Rows ι X V) : val u ⊥ = 0
  top {ι : Type} [Fintype ι] {X : C} (u : Rows ι X V) : val u ⊤ = 0
  radii {ι : Type} [Fintype ι] {X : C} (u : Rows ι X V) (A B : Subobject X)
      {a b : ℝ} (h : Real.exp (-a) + 1 ≤ Real.exp b) :
    val u (A ⊓ B) + val u (A ⊔ B) ≤ val u A + val u B +
      b * t.r.size (A ⊔ B) + (t.r.size A - t.r.size (A ⊓ B)) * a
  left (ε : ℝ) (he : 0 < ε) : ∃ K : ℝ, 0 ≤ K ∧ ∀ A : Subobject V,
    -val (.unit V) A ≤ ε + K * t.r.size A
  right (ε : ℝ) (he : 0 < ε) : ∃ K : ℝ, 0 ≤ K ∧ ∀ A : Subobject V,
    -val (.unit V) A ≤ ε + K * (t.r V - t.r.size A)

variable {t}

namespace Height

variable (h : Height t V)

abbrev one (A : Subobject V) : ℝ := h.val (.unit V) A

end Height

/-- Target of a monotone completion of an increasing sequence.
Only needed when rank tends to full and heights are bounded. -/
structure Closure (h : Height t W) (A : ℕ → Subobject W) (B : Subobject W) : Prop where
  le (i) : A i ≤ B
  full : t.r.size B = t.r W
  least {U} : (∀ i, A i ≤ U) → B ≤ U
  height (ε : ℝ) (he : 0 < ε) : ∀ᶠ i in atTop, h.one B ≤ h.one (A i) + ε
  continuity (j : ℕ) (T : Subobject W) (hT : A j ≤ T)
      (hr : t.r.size (A j) = t.r.size T) :
    Tendsto (fun i => t.e ((A i ⊓ T).grade (B ⊓ T))) atTop (𝓝 0)

/-- Downward limit. -/
structure Intersection (h : Height t W) (A : ℕ → Subobject W) (B : Subobject W) : Prop where
  le (i) : B ≤ A i
  full : t.r.size B = t.r W
  greatest {U} : (∀ i, U ≤ A i) → U ≤ B
  height : Tendsto (fun i => h.one (A i)) atTop (𝓝 (h.one B))

/-- Differential access: a height inequality at each accuracy for
the restrictions of an array map of the base lattice to all subobjects
of all admitted quotients. -/
def Height.Control (h : Height t V) {ι κ : Type} [Fintype ι] [Fintype κ]
    (f : arr V ι ⟶ arr V κ) (ε K : ℝ) : Prop :=
  h.val (std V ι) (kernelSubobject f) + h.val (std V κ) (imageSubobject f)
    ≤ ε + K * t.r V

variable (t)

/-- Height backend interface. `Liquid q` marks the quotients after
saturation (including the original lattice). -/
structure Bank (W : C) where
  h : Height t W
  complete (A : ℕ → Subobject W) (hm : Monotone A)
    (hb : ∃ K : ℝ, ∀ i, h.one (A i) ≤ K)
    (hr : Tendsto (fun i => t.r.size (A i)) atTop (𝓝 (t.r W))) :
    ∃ B, Closure h A B
  intersect (A : ℕ → Subobject W) (hm : Antitone A)
    (hb : ∃ K : ℝ, ∀ i, h.one (A i) ≤ K)
    (hr : ∀ i, t.r.size (A i) = t.r W) :
    ∃ B, Intersection h A B
  Liquid {Y X : C} : (Y ⟶ X) → Prop
  epi {Y X : C} {q : Y ⟶ X} : Liquid q → Epi q
  self (a : Tray C) : Liquid (𝟙 (a.obj W))
  sat (A : Subobject W) : ∃ T, A ≤ T ∧ t.r.size A = t.r.size T ∧ Liquid T.proj ∧
    ∀ f, Subobject.MapsTo f A A → Subobject.MapsTo f T T
  small (a : Tray C) {X : C} {q : a.obj W ⟶ X} (hq : Liquid q) (A : Subobject X) : Height t (A : C)
  access {ι κ : Type} [Fintype ι] [Fintype κ] (d : arr W ι ⟶ arr W κ)
    (ε : ℝ) (he : 0 < ε) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (a : Tray C)
      (d₀ : arr (a.obj W) ι ⟶ arr (a.obj W) κ)
      (_ : ((a.rows W).cols ι).Matches ((a.rows W).cols κ) d₀ d)
      {X : C} {q : a.obj W ⟶ X} (hq : Liquid q)
      (d' : arr X ι ⟶ arr X κ),
      d₀ ≫ amap _ q = amap _ q ≫ d' →
      ∀ (A : Subobject X) (f : arr (A : C) ι ⟶ arr (A : C) κ),
      f ≫ amap _ A.arrow = amap _ A.arrow ≫ d' →
      (small a hq A).Control f (a.n * ε) K

variable {t}

namespace Mass

variable (m : Mass C)

theorem bot_grade (A : Subobject X) : m ((⊥ : Subobject X).grade A) = m.size A := by
  rw [m.real_eq, m.ext.len_grade, m.ext.defect_bot, m.size_eq]

theorem grade_top (A : Subobject X) : m (A.grade ⊤) = m A.quot := by
  rw [m.real_eq, m.ext.len_grade, m.ext.defect_top_left, m.real_eq]

theorem zero (h : IsZero X) : m X = 0 := by
  rw [m.real_eq, m.ext.len_of_isZero h, ENNReal.toReal_zero]

end Mass

namespace Stats

variable (t) {A B : Subobject X}

theorem r_size (A : Subobject X) : t.r.size A = t.rank.size A := rfl

theorem r_grade (h : A ≤ B) : t.r (A.grade B) = t.r.size B - t.r.size A := by
  rw [t.r_eq, t.rank.len_grade, t.r_size, t.r_size]
  linarith [(t.rank.size_add_defect B A).trans (congrArg _ (sup_eq_left.mpr h))]

theorem r_quot (A : Subobject X) : t.r A.quot = t.r X - t.r.size A := by
  rw [← t.r.grade_top, t.r_grade le_top, t.r.size_top]

theorem size_le (A : Subobject X) : t.r.size A ≤ t.r X := (t.fin X).size_le A

theorem full_of_le (h : A ≤ B) (hr : t.r.size A = t.r X) : t.r.size B = t.r X :=
  le_antisymm (t.size_le B) (hr ▸ (t.fin X).size_mono h)

end Stats

namespace Height

variable (h : Height t V) {ι : Type} [Fintype ι]

theorem full (u : Rows ι X V) {A : Subobject X} (hr : t.r.size A = t.r X) :
    h.val u A = t.e A.quot := by
  rw [h.drop u le_top (by rwa [Mass.size_top]), h.top, zero_add, Mass.grade_top]

theorem one_full {A : Subobject V} (hr : t.r.size A = t.r V) :
    h.one A = t.e A.quot := h.full _ hr

include h in
theorem zero (hr : t.r V = 0) : IsZero V := by
  have e := h.drop (.unit V) (bot_le (a := ⊤)) (by simp [hr])
  rw [h.top, h.bot, zero_add, Mass.bot_grade, Mass.size_top] at e
  exact t.zero hr e.symm

theorem repeat_one (u : Rows ι X V) (A : Subobject V) :
    h.val u (u.cut A) = Fintype.card ι * h.one A :=
  h.replicate u.refines_unit A

theorem left_all (ε : ℝ) (he : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type} [Fintype ι] {X : C} (u : Rows ι X V) (A : Subobject X),
      -h.val u A ≤ Fintype.card ι * ε + K * t.r.size A := by
  obtain ⟨K, hK, hl⟩ := h.left ε he
  refine ⟨K, hK, fun u A => (neg_le_neg (h.grade u A)).trans ?_⟩
  rw [← Finset.sum_neg_distrib]
  refine (Finset.sum_le_sum (fun _ _ => hl _)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, (t.fin _).sum_size_part]
  simp

theorem right_all (ε : ℝ) (he : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type} [Fintype ι] {X : C} (u : Rows ι X V) (A : Subobject X),
      -h.val u A ≤ Fintype.card ι * ε + K * (t.r X - t.r.size A) := by
  obtain ⟨K, hK, hl⟩ := h.right ε he
  refine ⟨K, hK, fun u A => (neg_le_neg (h.grade u A)).trans ?_⟩
  rw [← Finset.sum_neg_distrib]
  refine (Finset.sum_le_sum (fun _ _ => hl _)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    (t.fin _).sum_size_part, t.r.rows u]
  simp

theorem bounded :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type} [Fintype ι] {X : C} (u : Rows ι X V) (A : Subobject X),
      -h.val u A ≤ Fintype.card ι * K := by
  obtain ⟨K, hK, hl⟩ := h.left_all 1 zero_lt_one
  refine ⟨1 + K * t.r V, add_nonneg zero_le_one (mul_nonneg hK (t.r.nonneg _)),
    fun u A => (hl u A).trans ?_⟩
  rw [mul_add, mul_left_comm _ K, ← t.r.rows u]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (t.size_le A) hK)

/-- Additive offset per coordinate making height nonnegative. -/
def offset : ℝ := h.bounded.choose

def cost (u : Rows ι X V) (A : Subobject X) : ℝ :=
  h.val u A + Fintype.card ι * h.offset

lemma offset_nonneg : 0 ≤ h.offset := h.bounded.choose_spec.1

lemma bounds (u : Rows ι X V) (A : Subobject X) :
    -h.val u A ≤ Fintype.card ι * h.offset :=
  h.bounded.choose_spec.2 u A

lemma one_bound (A : Subobject V) : -h.one A ≤ h.offset := by
  simpa using h.bounds (.unit V) A

lemma cost_nonneg (u : Rows ι X V) (A : Subobject X) :
    0 ≤ h.cost u A := by
  unfold cost
  linarith [h.bounds u A]

lemma cost_rep {κ τ : Type} [Fintype κ] [Fintype τ] {u : Rows ι X V}
    {v : Rows κ Y V} {w : Rows τ X Y} (hw : w.Refines u v)
    (A : Subobject Y) :
    h.cost u (w.cut A) = Fintype.card τ * h.cost v A := by
  rw [cost, h.replicate hw, cost, hw.card, Nat.cast_mul]
  ring

lemma cost_pair (u : Rows ι X V) (A B : Subobject X) (a : ℝ) :
    h.cost u (A ⊓ B) + h.cost u (A ⊔ B) ≤ h.cost u A + h.cost u B +
      Real.exp (-a) * t.r X + (t.r.size A - t.r.size (A ⊓ B)) * a := by
  have hp := h.radii u A B (Real.add_one_le_exp (Real.exp (-a)))
  unfold cost
  linarith only [hp, mul_le_mul_of_nonneg_left (t.size_le (A ⊔ B)) (Real.exp_pos (-a)).le]

lemma shrink {s : ℝ} (hs : 0 < s) : Real.exp (-(1/s)) + 1 ≤ Real.exp s := by
  refine le_trans (add_le_add ?_ le_rfl) (Real.add_one_le_exp s)
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _), mul_comm s,
    ← div_le_iff₀ hs]
  linarith only [Real.add_one_le_exp (1/s)]

lemma cost_vs_parts (u : Rows ι X V) (A : Subobject X) :
    ∑ i, h.one (u.part i A) ≤ h.cost u A :=
  (h.grade u A).trans (le_add_of_nonneg_right (mul_nonneg (by positivity) h.offset_nonneg))

lemma Control.mono {h : Height t V} {κ : Type} [Fintype κ] {f : arr V ι ⟶ arr V κ}
    {ε K K' : ℝ} (hf : h.Control f ε K) (le : K ≤ K') :
    h.Control f ε K' :=
  hf.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right le (t.r.nonneg _)))

end Height

end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
