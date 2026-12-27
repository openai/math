module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Cube.Density

/-!
Patches: syntax of planar placements and signed gaps.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Cube.Kakeya

open Set MeasureTheory
open scoped ENNReal

abbrev Line := ℝ →ᵃ[ℝ] ℝ
abbrev Target := ℝ → ℝ → ℤ

def constant : ℝ → Line := AffineMap.const ℝ ℝ

@[simp] lemma constant_apply (x z : ℝ) : constant x z = x := rfl

structure Window where
  a : ℝ
  b : ℝ
  left : 0 ≤ a
  order : a ≤ b
  right : b ≤ 1

namespace Window

def all : Window := ⟨0, 1, le_rfl, zero_le_one, le_rfl⟩
abbrev set (I : Window) := Ioc I.a I.b
def span (I : Window) := Icc I.a I.b
def len (I : Window) := I.b - I.a
def center (I : Window) := (I.b + I.a)/2

lemma sub (I : Window) : I.set ⊆ all.set := Ioc_subset_Ioc I.left I.right
lemma sub_span (I : Window) : I.set ⊆ I.span := Ioc_subset_Icc_self
lemma span_all (I : Window) : I.span ⊆ all.span := Icc_subset_Icc I.left I.right
lemma len_nn (I : Window) : 0 ≤ I.len := sub_nonneg.mpr I.order
lemma len_le (I : Window) : I.len ≤ 1 := by
  unfold len
  linarith only [I.right,I.left]
lemma center_mem (I : Window) : I.center ∈ I.span := by
  constructor <;> unfold center <;> linarith only [I.order]
lemma len_all : all.len = 1 := sub_zero _

end Window

abbrev whole := Window.all

def below (p : Line) (z y : ℝ) : ℤ := if y ≤ p z then 1 else 0

def curtain (I : Window) (p : Line) : Target :=
  fun z y => if z ∈ Ioc I.a I.b then below p z y else 0

def gap (I : Window) (l u : Line) : Target :=
  curtain I u - curtain I l

lemma gap_apply (I : Window) (l u : Line) (z y : ℝ) :
    gap I l u z y =
      if z ∈ I.set then (if y ≤ u z then 1 else 0) - (if y ≤ l z then 1 else 0) else 0 := by
  simp only [gap,Window.set,Pi.sub_apply,curtain,below]
  split <;> simp

lemma line_explicit (p : Line) (z : ℝ) : p z = z * p.linear 1 + p 0 := by
  refine (congrFun p.decomp z).trans ?_
  rw [Pi.add_apply]
  congr 1
  simpa using p.linear.map_smul z (1:ℝ)

/-- One placement. All its strips are assigned the same interval. -/
structure Spray (I : Window) (n : ℕ) (p : ℕ → Line) (h w : ℝ) : Prop where
  height : 0 ≤ h
  confines : ∀ z ∈ whole.set, ∀ i < n, 0 ≤ p i z ∧ p i z + h ≤ 1
  nn : 0 ≤ w
  -- Leakage bound in each vertical slice outside assignment.
  -- Stated with arbitrary shift and vertical rescaling.
  leak : ∀ z ∈ whole.set, z ∉ I.set → ∀ r H : ℝ, 0 ≤ H →
    volume (⋃ i ∈ Finset.range n, Ioc (r + H * p i z) (r + H * (p i z + h)))
      ≤ ENNReal.ofReal (H*w)

/-- `Patch target count assigns error` records strips to approximate a planar target.
We charge each assignment by strip thickness times length of assigned interval.
Errors include the leaks and dropped pieces. -/
inductive Patch : Target → ℝ → ℝ → ℝ → Prop
| zero : Patch 0 0 0 0
| drop (I : Window) (l u : Line) (w : ℝ) (hw : 0 ≤ w)
    (width : ∀ z ∈ I.set, l z ≤ u z ∧ u z - l z ≤ w) :
    Patch (gap I l u) 0 0 (I.len*w)
| place {I n p h w} (s : Spray I n p h w) :
    Patch (∑ i ∈ Finset.range n, gap I (p i) (p i + constant h))
      n (n * I.len * h) w
| neg {T c a e} : Patch T c a e → Patch (-T) c a e
| add {T c a e T' c' a' e'} :
    Patch T c a e → Patch T' c' a' e' → Patch (T+T') (c+c') (a+a') (e+e')
| mono {T c a e c' a' e'} : Patch T c a e → c ≤ c' → a ≤ a' → e ≤ e' →
    Patch T c' a' e'

lemma Patch.transfer {T T' : Target} {c a e c' a' e' : ℝ}
    (p : Patch T c a e) (h : T = T') (hc : c ≤ c') (ha : a ≤ a') (he : e ≤ e') :
    Patch T' c' a' e' :=
  h ▸ p.mono hc ha he

lemma Patch.sum {m : ℕ} {T : ℕ → Target} {c : ℝ} {a e : ℕ → ℝ}
    (h : ∀ i < m, Patch (T i) c (a i) (e i)) :
    Patch (∑ i ∈ Finset.range m, T i) (m*c)
      (∑ i ∈ Finset.range m, a i) (∑ i ∈ Finset.range m, e i) := by
  induction m with
  | zero => simpa using Patch.zero
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Nat.cast_succ, add_mul, one_mul]
    exact (ih (fun i hi => h i (by omega))).add (h _ (by omega))

/-- Consecutive subwindows. -/
structure Split (I J K L : Window) : Prop where
  ll : J.a = I.a
  jk : J.b = K.a
  kl : K.b = L.a
  rr : L.b = I.b

lemma Split.gap_add {I J K L : Window} (s : Split I J K L) (l u : Line) :
    gap J l u + gap K l u + gap L l u = gap I l u := by
  funext z y
  simp only [Pi.add_apply,gap_apply]
  generalize ((if y ≤ u z then (1:ℤ) else 0) - _) = a
  simp only [Window.set, s.ll,s.rr,s.jk,s.kl,mem_Ioc]
  have := J.order
  have := K.order
  have := L.order
  grind [Split]

/-- Cost per unit area, for a stage of gap recursion. -/
def Paid (c b g : ℝ) (T : Target) := Patch T c (2*g) (g*b)

variable {c c' b g g' : ℝ} {T T' : Target}

lemma Paid.patch (h : Paid c b g T) : Patch T c (2*g) (g*b) := h
lemma Paid.neg (h : Paid c b g T) : Paid c b g (-T) := h.patch.neg

lemma Paid.add (h : Paid c b g T) (h' : Paid c' b g' T') :
    Paid (c+c') b (g+g') (T+T') := by
  rw [Paid, mul_add, add_mul]
  exact h.patch.add h'.patch

lemma Paid.sum {m : ℕ} {T : ℕ → Target} {g : ℕ → ℝ}
    (h : ∀ i < m, Paid c b (g i) (T i)) :
    Paid (m*c) b (∑ i ∈ Finset.range m, g i) (∑ i ∈ Finset.range m, T i) := by
  rw [Paid, Finset.mul_sum, Finset.sum_mul]
  exact Patch.sum h

def area (I : Window) (l u : Line) := I.len * (u I.center - l I.center)

def bar (l : Line) (p : ℕ → Line) (h : ℝ) : ℕ → Line
| 0 => l
| i+1 => p i + constant h

def bundle (I : Window) (m : ℕ) (p : ℕ → Line) (h : ℝ) :=
  ∑ i ∈ Finset.range m, gap I (p i) (p i + constant h)

variable {m : ℕ} {p : ℕ → Line} {h : ℝ}

lemma Split.bundle_add {I J K L : Window} (s : Split I J K L) (m : ℕ) (p : ℕ → Line) (h : ℝ) :
    bundle J m p h + bundle K m p h + bundle L m p h = bundle I m p h := by
  rw [bundle,bundle,bundle,bundle,← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => s.gap_add _ _

lemma Paid.bundle {I : Window}
    (hs : ∀ i < m, Paid c b (area I (p i) (p i + constant h))
      (gap I (p i) (p i + constant h))) :
    Paid (m*c) b (m*I.len*h) (bundle I m p h) := by
  simpa [area,mul_assoc,Kakeya.bundle] using Paid.sum hs

lemma paid_middle {I : Window} {l u : Line}
    (hs : ∀ i < m, Paid c b (area I (bar l p h i) (p i))
      (gap I (bar l p h i) (p i)))
    (ht : Paid c b (area I (bar l p h m) u) (gap I (bar l p h m) u)) :
    Paid ((m:ℝ)*c+c) b (area I l u - m*I.len*h)
      (gap I l u - bundle I m p h) := by
  induction m generalizing u with
  | zero => simpa [bar,bundle] using ht
  | succ m ih =>
    have d := (ih (fun i hi => hs i (by omega)) (hs m (by omega))).add ht
    rw [bar] at d
    rw [bundle,Finset.sum_range_succ, ← bundle, Nat.cast_succ]
    convert d using 1
    · ring
    · simp [area]
      ring
    · unfold gap
      abel

/-- The three thirds L,M,R and the two collars X,Y forming J with M. -/
structure Thirds (I L M R X J Y : Window) : Prop where
  outer : Split I L M R
  collar : Split J X M Y
  l : L.len = I.len/3
  m : M.len = I.len/3
  r : R.len = I.len/3
  x : X.len = I.len/96
  y : Y.len = I.len/96

namespace Thirds

private def sub (I : Window) (i j : ℝ) (h : 0 ≤ i ∧ i ≤ j ∧ j ≤ 96) : Window where
  a := I.a + i/96*I.len
  b := I.a + j/96*I.len
  left := by
    have := h.1
    exact add_nonneg I.left (mul_nonneg (by positivity) I.len_nn)
  order := by
    have := I.len_nn
    have := h.2.1
    gcongr
  right := by
    have := mul_le_mul_of_nonneg_right (show j/96 ≤ 1 by linarith only [h.2.2]) I.len_nn
    unfold Window.len at *
    linarith only [this,I.right]

lemma exists_thirds (I : Window) : ∃ L M R X J Y, Thirds I L M R X J Y := by
  refine ⟨sub I 0 32 (by norm_num), sub I 32 64 (by norm_num), sub I 64 96 (by norm_num),
    sub I 31 32 (by norm_num), sub I 31 65 (by norm_num), sub I 64 65 (by norm_num),
    ⟨?_,rfl,rfl,?_⟩, ⟨rfl,rfl,rfl,rfl⟩,?_,?_,?_,?_,?_⟩ <;>
    simp only [Window.len,sub] <;> ring

variable {I L M R X J Y : Window}

variable (s : Thirds I L M R X J Y)
include s

lemma inside :
    L.span ⊆ I.span ∧ M.span ⊆ I.span ∧ R.span ⊆ I.span := by
  have := s.outer
  have := L.order
  have := M.order
  have := R.order
  refine ⟨Icc_subset_Icc ?_ ?_, Icc_subset_Icc ?_ ?_, Icc_subset_Icc ?_ ?_⟩ <;> grind [Split]

lemma j : J.len = I.len*17/48 := by
  have := s.collar
  have := s.x
  have := s.y
  have := s.m
  grind [Window.len,Split]

lemma centers : L.center + R.center = 2 * I.center ∧ M.center = I.center := by
  have := s.outer
  have := s.l
  have := s.r
  grind [Window.len,Window.center,Split]

lemma outer_area (l u : Line) :
    area L l u + area R l u = 2/3 * area I l u := by
  have hp (p : Line) : p L.center + p R.center = 2*p I.center := by
    rw [line_explicit p L.center,line_explicit p R.center,line_explicit p I.center]
    linear_combination p.linear 1 * s.centers.1
  unfold area
  rw [s.l,s.r]
  linear_combination (I.len / 3) * hp u - (I.len / 3) * hp l

lemma middle_height {p : Line} (hp : ∀ z ∈ I.span, 0 ≤ p z) {z} (hz : z ∈ M.span) :
    2/3 * p I.center ≤ p z := by
  have hy : 3*z - 2*I.center ∈ I.span := by
    have := s.m
    have := s.centers.2
    constructor <;> grind [Window.span,Window.center,Window.len]
  have := hp _ hy
  rw [line_explicit] at this
  rw [line_explicit, line_explicit p z]
  linarith only [this]

lemma outside (h : 0 < M.len) {z} (hz : z ∉ J.set) :
    (z-M.a)/M.len ≤ -1/32 ∨ 33/32 ≤ (z-M.a)/M.len := by
  have := s.collar
  have := s.x
  have := s.y
  have := s.m
  rw [div_le_iff₀ h,le_div_iff₀ h]
  grind [Window.len,Split]

end Thirds

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Cube.Kakeya
