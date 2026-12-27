module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mu
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed.Height


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops

open _root_.CategoryTheory CategoryTheory Limits SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count CountCat Filter

open Real Mixed

variable {K : Type} {P : K → Pencil}

namespace Twist
variable (P) [Fintype K] {x y : K → ℚ}

/-- Accumulate real charges by weighted total. -/
def meter {P : K → Pencil} (c : TSec P → ℝ) (t : Twist P) :=
  t.total fun σ r => r * c σ

lemma meter_shiftX (c : TSec P → ℝ) (hx : 0 ≤ x) :
    meter c (shiftX P x) =
      ∑ i, x i * (c (.X P i) / (P i).deg) := by
  have h i : (slide P x i : ℝ) = x i / ((P i).deg:ℝ) := by
    exact_mod_cast slide_eq P hx i
  simp [meter, shiftX, total_sum, h]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma meter_shiftX_add (c : TSec P → ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    meter c (shiftX P (x+y)) = meter c (shiftX P x) + meter c (shiftX P y) := by
  rw [meter_shiftX _ _ (add_nonneg hx hy), meter_shiftX _ _ hx, meter_shiftX _ _ hy]
  simp [add_mul, Finset.sum_add_distrib]

variable {P} [DecidableEq K]

def fee (t : Twist P) := t.meter coarse

@[simp] lemma fee_zero : fee (0 : Twist P) = 0 := by simp [fee, meter]
@[simp] lemma fee_twist (σ : TSec P) (r) : (twist σ r).fee = r * coarse σ := by simp [fee, meter]
@[simp] lemma fee_add (t s : Twist P) : (t+s).fee = t.fee + s.fee := by simp [fee, meter]

lemma height_le_fee (t : Twist P) : t.height ≤ t.fee := by
  induction t using Twist.induction <;> simp
  exact add_le_add (by assumption) (mul_le_mul_of_nonneg_left (height_le_coarse _) (by positivity))

variable (P)

lemma fee_shiftX (hx : 0 ≤ x) :
    (shiftX P x).fee =
      ∑ i, x i * (coarse (.X P i) / (P i).deg) :=
  meter_shiftX _ _ hx

lemma fee_shiftX_add (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (shiftX P (x+y)).fee = (shiftX P x).fee + (shiftX P y).fee :=
  meter_shiftX_add _ _ hx hy

end Twist

namespace Mixed

structure Slice (P : K → Pencil) where
  x : Pt P
  i : K
  low : ∀ j, j ≠ i → x j ∈ Low (P j)
  b : ℝ
  large : 1 ≤ b

structure Disk (P : K → Pencil) where
  x : Pt P
  low : ∀ j, x j ∈ Low (P j)
  F : Level
  v : Place F
  rate : ℝ
  pos : 0 < rate

inductive Test (P : K → Pencil)
  | divisor (S : Slice P)
  | disk (D : Disk P)

namespace Disk

variable (D : Disk P)

def here (w : AbsPlace) : Prop := w.res D.F = D.v
def cell : Pole := (Cell.place D.F D.v).pole
open Classical in
def alpha : ℝ := if D.v.below ℚ = .infinite ratInf then 1 else 0

lemma cell_pos : 0 < D.cell := Cell.pole_pos _
lemma isPin : D.cell.IsPin := by intro z; simp [cell, Cell.pole, Cell.set]

lemma alpha_nonneg : 0 ≤ D.alpha := by unfold alpha; split <;> norm_num

open Classical in
lemma cell_apply (w : AbsPlace) :
    D.cell (.inl w) = if D.here w then 1 else 0 := by
  simp [cell, Cell.pole, Cell.set, here, Set.indicator]

lemma alpha_eq {w} (h : D.here w) : Pole.H (.inl w) = D.alpha := by
  have : w.base = D.v.below ℚ := by rw [←w.below D.F]; exact congrArg _ h
  rw [Pole.H_inl, alpha, ←this]; split <;> simp_all [AbsPlace.IsArch]

def peak (a : Qbar) :=
  sSup ((fun w : AbsPlace => w.abs a) '' {w | D.here w})

lemma le_peak (a) {w} (h : D.here w) : w.abs a ≤ D.peak a :=
  le_csSup ((AbsPlace.finite_range_abs a).bddAbove.mono (Set.image_subset_range ..))
    (Set.mem_image_of_mem _ h)

variable [Fintype K] [DecidableEq K]

def floorG (σ : TSec P) := Real.log (D.peak (ptEval D.x σ.s) + exp (coarse σ - D.rate))
def g (σ : TSec P) := min (D.alpha * σ.height) (D.floorG σ)

end Disk

abbrev Expr (P : K → Pencil) := Term (Marker P)

/-- Fixed right-associated bracketing of sums of jet scores. -/
def stick (x : Pt P) (wt : K → ℝ) (i : K) : List K → Expr P
  | [] => .scale (.atom (.jet i (x i))) (wt i)
  | j :: l => .add (.scale (.atom (.jet i (x i))) (wt i)) (stick x wt j l)

variable [Fintype K] [DecidableEq K]

namespace Slice

variable (S : Slice P)

def wt (j) := if j = S.i then 1 else S.b
def others := Finset.univ.erase S.i

def ord (σ : TSec P) := (rest S.others S.x σ.s).order S.i (S.x S.i)

open Classical in
def quota (σ : TSec P) :=
  if S.ord σ = ⊤ then S.b else min S.b (S.ord σ).toNat

lemma quota_nonneg (σ : TSec P) : 0 ≤ S.quota σ := by
  have := zero_le_one.trans S.large
  unfold quota; split <;> positivity

omit [Fintype K] in
lemma wt_pos (i) : 0 < S.wt i := by
  unfold wt; split
  · exact zero_lt_one
  · exact zero_lt_one.trans_le S.large

end Slice

def Disk.listen (D : Disk P) (l : List K) : Expr P :=
  let pin := Term.atom (Marker.pin D.cell)
  match l with
  | [] => pin
  | i :: l' => .add pin (.scale (stick D.x (fun _ => 1) i l') D.rate)

namespace Test

def expr : Test P → Expr P
  | .divisor S => stick S.x S.wt S.i S.others.toList
  | .disk D => D.listen Finset.univ.toList

lemma induct_expr (motive : Expr P → Prop)
    (jet : ∀ i z, motive (.atom (.jet i z)))
    (pin : ∀ d : Pole, d.IsPin → 0 < d → motive (.atom (.pin d)))
    (scale : ∀ e r, 0 < r → motive e → motive (e.scale r))
    (plus : ∀ e f, motive e → motive f → motive (e.add f))
    (T : Test P) :
    motive T.expr := by
  have h (x) (w) (hw : ∀ i, 0 < w i) (i l) : motive (stick x w i l) := by
    induction l generalizing i with
    | nil => exact scale _ _ (hw _) (jet ..)
    | cons j l ih => exact plus _ _ (scale _ _ (hw _) (jet ..)) (ih j)
  cases T with
  | divisor S => exact h _ _ S.wt_pos ..
  | disk D =>
    rw [expr]
    cases (Finset.univ (α:=K)).toList with
    | nil => exact pin _ D.isPin D.cell_pos
    | cons i l =>
      exact plus _ _ (pin _ D.isPin D.cell_pos)
        (scale _ _ D.pos (h _ _ (fun _ => zero_lt_one) i l))

def slope : Test P → ℝ
  | .divisor _ => 0
  | .disk D => D.alpha

def mark (T : Test P) (σ : TSec P) : ℝ :=
  match T with
  | .divisor S => S.quota σ
  | .disk D => -D.g σ

def threshold (T : Test P) (t : Twist P) (L : ℝ) :=
  T.slope * L + t.meter T.mark

variable (T : Test P)

lemma threshold_add (t s : Twist P) (L M) :
    T.threshold (t+s) (L+M) = T.threshold t L + T.threshold s M := by
  simp only [threshold, Twist.meter, Twist.total_add]; ring

open Twist in
lemma threshold_shiftX_add {x y : K → ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (t : Twist P) (L) :
    T.threshold (t + shiftX P (x+y)) L =
      T.threshold (t + (shiftX P x + shiftX P y)) L := by
  simpa only [threshold, meter, total_add, add_right_inj]
    using meter_shiftX_add P T.mark hx hy

lemma growth (σ : TSec P) {h} (hh : σ.height ≤ h) :
    0 ≤ T.mark σ + T.slope * h := by
  cases T with
  | divisor S => simpa only [mark, slope, zero_mul, add_zero] using S.quota_nonneg σ
  | disk D =>
    rw [mark, slope, add_comm, ←sub_eq_add_neg, sub_nonneg]
    exact (min_le_left ..).trans (mul_le_mul_of_nonneg_left hh D.alpha_nonneg)

lemma threshold_split (t : Twist P) (u v : TSec P) (r : ℚ≥0) (L) :
    ∃ A B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ J : Bend,
      T.threshold (t + J.side u v r) (L - J.fee u v r (log 2)) =
        A + J.a * B + J.b * C := by
  let h := max u.height v.height
  have hr : 0 ≤ (r:ℝ) := by positivity
  refine ⟨T.threshold t (L - r * (log 2 + h)), _, _,
    mul_nonneg hr (T.growth u (le_max_left _ v.height)),
    mul_nonneg hr (T.growth v (le_max_right u.height _)), fun J => ?_⟩
  have a : (J.l : ℝ) = J.a := by exact_mod_cast J.coe_l
  have b : (J.r : ℝ) = J.b := by exact_mod_cast J.coe_r
  simp [threshold, Twist.meter, Bend.side, Bend.fee, Bend.gap, a, b, h]
  ring

end Test
end Mixed
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops
