module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalyst.API
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.GateAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ScalarAPI
public import OAI.NumberTheory.Langlands.Bose.NuAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Process
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Helpers
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalyst.Target

/-!
# Component addition

We use the credit lemma after picking scalar parameters. In particular r (tail depth in units of one block) can be chosen before digit base m.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Catalyst

noncomputable section

open Filter Bose Oscillator Literal
open scoped NNRat

private theorem pick {x : ℝ} (hx : 0 < x) (a : ℝ) :
    ∃ n : ℕ, 0 < n ∧ a < n*x := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (a/x))
  rw [max_lt_iff, Nat.cast_pos, div_lt_iff₀ hx] at hn
  exact ⟨_,hn⟩

private theorem small {q : ℚ≥0} (hq : 0 < q) {δ : ℝ} (hδ : 0 < δ)
    {r : ℕ} (b : ℝ)
    {v C : ℝ} (hv : 0 < v) (hC : 0 < C) :
    ∃ R : Radix, R.r = r ∧
    ∃ h : ℚ≥0, 0 < h ∧ q = h * R.length ∧
      b*h ≤ δ ∧ (4*R.m+1)*h*C ≤ v := by
  -- m large → m h ≤ q/m
  obtain ⟨m,hm⟩ := exists_nat_gt (max 1 (max (b*q/δ) (5*C*q/v)))
  rw [max_lt_iff, max_lt_iff, div_lt_iff₀ hδ, div_lt_iff₀ hv] at hm
  have mpos : 0 < (m : ℝ) := zero_lt_one.trans hm.1
  let R : Radix := ⟨m,r,Nat.cast_pos.mp mpos⟩
  have rp : 0 < R.length := Nat.add_pos_left R.blocks_pos _
  let h := q/(R.length:ℚ≥0)
  have hp : 0 < h := div_pos hq (by positivity)
  have l : h * R.length = q := div_mul_cancel₀ _ (by positivity)
  have l' : (h:ℝ) * R.length = q := by exact_mod_cast l
  have ge : (m:ℝ)*m ≤ R.length := by simp [R,Radix.length,Radix.blocks]
  refine ⟨R,rfl,h,hp,l.symm, ?_, ?_⟩
  · rw [← mul_le_mul_iff_left₀ (Nat.cast_pos.mpr rp), mul_assoc, l', mul_comm δ]
    exact hm.2.1.le.trans (mul_le_mul_of_nonneg_right
      ((le_mul_of_one_le_right mpos.le hm.1.le).trans ge) hδ.le)
  · rw [← mul_le_mul_iff_right₀ mpos]
    refine le_trans ?_ hm.2.2.le
    rw [← l', show (m:ℝ)*((4*R.m+1)*h*C) = C*h*((4*m+1)*m) from by dsimp [R]; ring]
    have i : ((4:ℝ)*m+1)*m ≤ 5*R.length := by
      nlinarith only [ge, mul_le_mul_of_nonneg_right hm.1.le mpos.le]
    exact (mul_le_mul_of_nonneg_left i (by positivity)).trans (le_of_eq (by ring))

variable {z : Plane} {b d W η ε δ : ℝ}

private theorem term_loss (R : Radix) (j) {h : ℝ} (hp : 0 ≤ h)
    (hs : ((5*R.r+1)*|b|)*h ≤ δ) :
    R.length*h*b - R.total j*(h*b) ≤ δ := by
  obtain ⟨lo,hi⟩ := R.bounds j
  have lo' : (R.total j:ℝ) ≤ R.length := by exact_mod_cast lo
  have hi' : (R.length:ℝ) - R.total j ≤ 5*R.r+1 := by
    rw [sub_le_iff_le_add', ← add_assoc]; exact_mod_cast hi
  calc
    _ = ((R.length:ℝ) - R.total j)*b*h := by ring
    _ ≤ ((R.length:ℝ) - R.total j)*|b| *h := by gcongr; exact le_abs_self _
    _ ≤ ((5*R.r+1)*|b|)*h := by gcongr
    _ ≤ _ := hs

theorem exists_market [NuAPI] [SlabAPI] (z : Plane) (b : ℝ) (d : ℝ)
    (hW : 0 < W) (hη : 0 < η) (hε : 0 < ε)
    {q : ℚ≥0} (hq : 0 < q) :
    ∃ h : ℚ≥0, 0 < h ∧ ∀ᶠ s in atTop, Nonempty (Market z b d s W η ε q h) := by
  obtain ⟨δ,hδ,margin⟩ : ∃ δ : ℝ, 0 < δ ∧ q*η = 32*δ :=
    ⟨q*η/32, by positivity, by ring⟩
  have cp : 0 < rate z W := by unfold rate; positivity
  obtain ⟨B,hB,tail⟩ := pick (show 0 < ε/4 by positivity) (rate z W*q)
  obtain ⟨n,hn,spread⟩ := pick (show 0 < ε/2 by positivity) (rate z W*q/δ)
  obtain ⟨gap,hgap,span⟩ : ∃ g : ℝ, 0 < g ∧ n*g = δ :=
    ⟨δ/n, by positivity, mul_div_cancel₀ _ (by positivity)⟩
  obtain ⟨r,hr,cover⟩ := pick hgap (q*(b-η) - (q*d-B))
  obtain ⟨R,rfl,h,hpos,he,slack,cost⟩ := small hq hδ (r := r)
    (max ((5*r+1)*|b|) (max (-d*r) (-d)))
    (show 0 < ε/4 by positivity)
    (show 0 < rate z W*r/δ by positivity)
  have eq : (R.length:ℝ) * h = q := by rw [mul_comm]; exact_mod_cast he.symm
  have hp : 0 < (h:ℝ) := by positivity
  have step : gap / h * h = gap := div_mul_cancel₀ _ hp.ne'
  rw [max_mul_of_nonneg _ _ hp.le, max_mul_of_nonneg _ _ hp.le, max_le_iff,
    max_le_iff] at slack
  refine ⟨h,hpos, ?_⟩
  filter_upwards [eventually_sale z hp hW hδ,
    eventually_sale z (show 0 < (R.r:ℝ) * h by positivity) hW hδ,
    eventually_sale z (show 0 < (R.length:ℝ) * h by rw [eq]; positivity)
      hW (Nat.cast_pos.mpr hB)] with s sale short long
  refine ⟨{
    R := R
    n := n
    δ := δ
    B := B
    f := -2*δ
    g := fun i ↦ -3*δ + i*gap
    tax := gap / h
    low := q*d-B
    length := he
    sale := sale
    short := short
    long := long
    tax_nonneg := by positivity
    transfer := by rw [mul_left_comm, step]; exact cover.le
    low_le := by rw [eq]
    crumb := by linarith only [slack.2.1]
    haul := by
      intro i hi
      have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hi) hgap.le
      linarith only [slack.2.2, this, span]
    spacing := by intro i; rw [step,Nat.cast_add,Nat.cast_one]; exact le_of_eq (by ring)
    scores := ?_
    spread := ?_
    cost := ?_
  }⟩
  · intro i j
    have l := term_loss R j hp.le slack.1
    rw [eq] at l
    linarith only [l,hδ,margin, show 0 ≤ (i:ℝ)*gap by positivity]
  · have l : (R.blocks:ℝ)*h ≤ q := by
      rw [← eq]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.le_add_right ..)) hp.le
    rw [← mul_div_assoc, mul_left_comm (R.blocks:ℝ)]
    refine lt_of_le_of_lt ?_ spread
    gcongr
  · rw [eq, show ε/2 = ε/4 + ε/4 by ring]
    refine add_le_add (le_trans (le_of_eq ?_) cost)
      ((div_le_iff₀' (Nat.cast_pos.mpr hB)).mpr tail.le)
    ring

theorem component_add [NuAPI] [SlabAPI] [StripAPI] [IncrementAPI]
    [GateAPI] [Process] [Helpers] :
    AddTheorem where
  charge_add z b {_} hq {d _} hd hW {_ _} hη hε := by
    obtain ⟨h,pos,ms⟩ := exists_market z b d hW hη hε hq
    refine ⟨h,pos, ?_⟩
    filter_upwards [ms] with s ⟨m⟩
    intro t p _ N L _ _ a c P K u X Y x hk held hx hy ax ay
    obtain ⟨D,rfl,rfl,pr⟩ := present_of_split hx hy
    exact m.charge a hq hd.le hk pr held (by rintro (_|_); exact ax; exact ay)

end
end Catalyst

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
