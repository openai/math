module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Graph.Geom


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Graph

open P2 Real


/-- Margin hypotheses with normalized target error δ.
R reciprocal translation scale; L prime scale; X far prime scale;
W logarithmic costs; H vertical width. -/
structure Budget (R L X C W H δ : ℝ) : Prop extends Band R L X C where
  w1 : 1 ≤ W
  log_le : Real.log (C*L) ≤ W
  h1 : 1 ≤ H
  h_le : H ≤ √R * √L
  src : W*C^4*R / H ≤ δ/100
  d_le : δ ≤ 1

variable {R L X C W H δ : ℝ}

namespace Budget

def S (_ : Budget R L X C W H δ) := W*C^4*R
def T (_ : Budget R L X C W H δ) := W*C^4/L
def K (_ : Budget R L X C W H δ) := √R * √L

variable (b : Budget R L X C W H δ)
include b

def gap := b.K*b.T

lemma w0 : 0 < W := zero_lt_one.trans_le b.w1
lemma h0 : 0 < H := zero_lt_one.trans_le b.h1
lemma k1 : 1 ≤ b.K := b.h1.trans b.h_le
lemma k0 : 0 < b.K := zero_lt_one.trans_le b.k1

lemma c_pow : C ≤ C^4 := le_self_pow₀ b.c1 (by decide)

lemma c_w : C ≤ W*C^4 :=
  b.c_pow.trans (le_mul_of_one_le_left (pow_nonneg b.c0.le _) b.w1)

lemma cr_le : C*R ≤ b.S := mul_le_mul_of_nonneg_right b.c_w b.r0.le

lemma cl_le : C/L ≤ b.T := div_le_div_of_nonneg_right b.c_w b.l0.le

lemma s2 : W*(C*R)*2 ≤ b.S := by
  have h : C*2 ≤ C^4 := calc
    _ ≤ C*C := mul_le_mul_of_nonneg_left (by linarith only [b.cr]) b.c0.le
    _ ≤ _ := by rw [← sq]; exact pow_le_pow_right₀ b.c1 (by decide)
  calc
    _ = W*(C*2)*R := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h b.w0.le) b.r0.le

lemma t2 : W*(C/L)*C ≤ b.T := by
  calc
    _ = W*C^2/L := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ b.c1 (by decide : 2 ≤ 4)) b.w0.le) b.l0.le

lemma s1 : 1 ≤ b.S :=
  (one_le_mul_of_one_le_of_one_le b.c1 b.r1).trans b.cr_le
lemma s0 : 0 < b.S := zero_lt_one.trans_le b.s1
lemma t0 : 0 < b.T := (div_pos b.c0 b.l0).trans_le b.cl_le
lemma gap_pos : 0 < b.gap := mul_pos b.k0 b.t0

lemma gap_mul : b.gap * b.K = b.S := by
  have := b.l0
  unfold gap K T S
  field_simp
  rw [sq_sqrt b.r0.le, sq_sqrt b.l0.le]
  ring

lemma gap_eq : b.gap = W*C^4 * √R / √L := by
  have := b.l0
  have := b.c0
  have := b.r0
  have := b.w0
  unfold gap K T
  field_simp
  rw [sq_sqrt b.l0.le]

lemma gap_le : b.gap ≤ δ/100 :=
  le_trans ((le_div_iff₀ b.h0).mpr
    ((mul_le_mul_of_nonneg_left b.h_le b.gap_pos.le).trans b.gap_mul.le)) b.src

lemma t_gap : b.T ≤ b.gap := le_mul_of_one_le_left b.t0.le b.k1

lemma dpos : 0 < δ := by linarith only [b.gap_le,b.gap_pos]

lemma s_div : b.S / H ≤ δ/100 := b.src
lemma s_le : b.S ≤ δ/100*H := (div_le_iff₀ b.h0).mp b.s_div
lemma ht_le : H*b.T ≤ δ/100 :=
  (mul_le_mul_of_nonneg_right b.h_le b.t0.le).trans b.gap_le

lemma s_small : b.S ≤ H/100 := by
  rw [← one_div_mul_eq_div]
  exact b.s_le.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right b.d_le (by norm_num)) b.h0.le)

lemma ht_small : H*b.T ≤ 1/100 :=
  b.ht_le.trans (div_le_div_of_nonneg_right b.d_le (by norm_num))

lemma mesh : 1/X^6 ≤ b.T :=
  le_trans ((one_div_le_one_div_of_le b.l0
      (b.upper.trans (le_self_pow₀ b.x1 (by decide)))).trans
        (div_le_div_of_nonneg_right b.c1 b.l0.le)) b.cl_le

lemma src_mass : C*R * (1/X^6) ≤ 1/100 := by
  have hx := b.x0
  exact le_trans (mul_le_mul (b.cr_le.trans (b.s_small.trans
    (by linarith only [b.h0] : H/100 ≤ H))) b.mesh (by positivity) b.h0.le)
    b.ht_small

/-- The numerical hypotheses allow taking the target at
the sharp rate O(WR/H). -/
lemma tighten : Budget R L X C W H (100*(b.S/H)) where
  toBand := b.toBand
  w1 := b.w1
  log_le := b.log_le
  h1 := b.h1
  h_le := b.h_le
  src := by unfold S; exact le_of_eq (by ring)
  d_le := by linarith only [b.s_div,b.d_le]

end Budget

/-! ## Duration estimates -/

namespace Sides

variable {F : Level} {I Y : Type} [Fintype Y] (S : Sides F I Y)

/-- Source thickness term d at a linking place. -/
def tip (q : Nat.Primes) (y : I × Y) := exp (S.cell y).b * S.ρ y * log (size q)

/-- Sink thickness term τ. -/
def toll (H : ℝ) (q : Nat.Primes) (y : I × Y) := H * (S.ρ y * weight q)

lemma tip_pos (q y) : 0 < S.tip q y :=
  mul_pos (mul_pos (exp_pos _) (S.pos y)) (log_pos (one_lt_size q))

lemma toll_pos (hh : 0 < H) (q y) : 0 < S.toll H q y :=
  mul_pos hh (mul_pos (S.pos y) (weight_pos q))

end Sides

namespace Geom

open Set

variable {F : Level} {I J Y Z : Type} [Fintype Y] [Fintype Z]
variable {S : Sides F I Y} {T : Sides F J Z}
variable (g : Geom S T R L X C) (b : Budget R L X C W H δ)

include g b

lemma src_mass_ok (y) : S.mass y ≤ 1/100 :=
  (mul_le_mul (g.rho_src _)
    ((S.cell y).vol_le.trans (g.fine_src y).2)
    (S.cell y).vol_pos.le (mul_pos b.c0 b.r0).le).trans b.src_mass

lemma edge_size {y z q}
    (ht : (S.cell y).Hit (T.cell z) (log (size q))) :
    T.ρ z * weight q ≤ √R*b.T := by
  obtain ⟨hl,hr⟩ := g.hit_bounds ht
  have hi : 1 / size q ≤ C/L := by
    simpa using one_div_le_one_div_of_le (div_pos b.l0 b.c0) hl
  rw [weight, ← mul_one_div]
  calc
    _ ≤ (C*√R)*(W*(C/L)) :=
      mul_le_mul (g.rho_snk z)
        (mul_le_mul ((log_le_log (size_pos q) hr).trans b.log_le) hi
          (one_div_pos.mpr (size_pos q)).le b.w0.le)
        (mul_pos (log_pos (one_lt_size q)) (one_div_pos.mpr (size_pos q))).le
        (mul_nonneg b.c0.le (sqrt_nonneg _))
    _ = √R*(W*(C/L)*C) := by ring
    _ ≤ √R*b.T := mul_le_mul_of_nonneg_left b.t2 (sqrt_nonneg _)

lemma edge_small {y z q}
    (ht : (S.cell y).Hit (T.cell z) (log (size q))) :
    T.ρ z * weight q ≤ δ/100 := by
  refine (g.edge_size b ht).trans (le_trans ?_ b.gap_le)
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (sqrt_nonneg _) (one_le_sqrt.mpr b.l1)) b.t0.le

lemma tip_le {y z q} (ht : (S.cell y).Hit (T.cell z) (log (size q))) :
    S.tip q y ≤ b.S :=
  calc
    _ ≤ 2 * (C*R) * W := mul_le_mul
      (mul_le_mul (g.src_exp (right_mem_Icc.mpr (S.cell y).lt.le))
        (g.rho_src y) (S.pos y).le (by norm_num))
      ((log_le_log (size_pos _) (g.hit_bounds ht).2).trans b.log_le)
      (log_pos (one_lt_size q)).le
      (by have := b.c0; have := b.r0; positivity)
    _ = W * (C*R) * 2 := by ring
    _ ≤ _ := b.s2

lemma duration_le {y z q} (ht : (S.cell y).Hit (T.cell z) (log (size q))) :
    T.toll H q z + S.tip q y ≤ δ/50*H :=
  calc
    _ ≤ H*(δ/100) + δ/100*H :=
      add_le_add (mul_le_mul_of_nonneg_left (g.edge_small b ht) b.h0.le)
        ((g.tip_le b ht).trans b.s_le)
    _ = _ := by ring

end Geom


open Filter Topology

variable (p : Plan)

def nearH (n : ℕ) := p.R n * p.B n ^ 4
def copies (n : ℕ) := ⌊√(p.R n) * √(p.X n) / nearH p n⌋₊
def farH (n : ℕ) := copies p n * nearH p n

lemma bands (hc : 8 ≤ C) :
    ∀ᶠ n in atTop,
      Band (p.R n) (nearL p n) (p.X n) C ∧
      Band (p.R n) (p.X n) (p.X n) C := by
  obtain ⟨d,hd,h⟩ := p.R_bound
  have hx : ∀ᶠ n in atTop, d * p.X n ^ p.a * p.B n ^ 10 ≤ p.X n := by
    monomial_speed p.scale [p.a_lt]
  filter_upwards [p.R_tendsto.eventually (eventually_ge_atTop 4),
      p.R_tendsto.eventually (eventually_gt_atTop (C^3)), hx] with n h4 hr hx
  have hl : C^3 < nearL p n :=
    hr.trans_le (le_mul_of_one_le_right (p.R_pos n).le (one_le_pow₀ (p.one_le_B n)))
  have hu : nearL p n ≤ p.X n :=
    (mul_le_mul_of_nonneg_right (h n) (pow_nonneg (p.B_pos n).le 10)).trans hx
  exact ⟨⟨hc,h4,hl,hu⟩,⟨hc,h4,hl.trans_le hu,le_rfl⟩⟩

lemma nearH_ge (n) : 1 ≤ nearH p n :=
  one_le_mul_of_one_le_of_one_le (p.R_ge n) (one_le_pow₀ (p.one_le_B n))

lemma nearH_pos (n) : 0 < nearH p n := zero_lt_one.trans_le (nearH_ge p n)

lemma nearH_mul (n) : p.B n * nearH p n = √(p.R n) * √(nearL p n) := by
  rw [nearL, nearH, sqrt_mul (p.R_pos n).le, ← mul_assoc (√(p.R n)), mul_self_sqrt (p.R_pos n).le,
    show p.B n ^ 10 = (p.B n ^ 5)^2 from pow_mul _ 5 2,
    sqrt_sq (pow_nonneg (p.B_pos n).le _)]
  ring

lemma nearH_le (n) : nearH p n ≤ √(p.R n) * √(nearL p n) :=
  (le_mul_of_one_le_left (nearH_pos p n).le (p.one_le_B n)).trans (nearH_mul p n).le

lemma farH_le (n) : farH p n ≤ √(p.R n) * √(p.X n) :=
  (le_div_iff₀ (nearH_pos p n)).mp (Nat.floor_le (by have := nearH_pos p n; positivity))

lemma farH_asymptotic :
    Tendsto (fun n => farH p n / (√(p.R n) * √(p.X n))) atTop (𝓝 1) := by
  have h : Tendsto (fun n => √(p.R n) * √(p.X n) / nearH p n) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ p.B_tendsto
    filter_upwards [bands p le_rfl] with n h
    rw [le_div_iff₀ (nearH_pos p n), nearH_mul]
    gcongr; exact h.1.upper
  refine (tendsto_nat_floor_div_atTop.comp h).congr (fun n => ?_)
  rw [Function.comp_apply, div_div_eq_mul_div]; rfl

lemma farH_ge :
    ∀ᶠ n in atTop, 1 ≤ farH p n ∧ √(p.R n) * √(p.X n) ≤ 2 * farH p n := by
  filter_upwards [bands p le_rfl,
    (farH_asymptotic p).eventually (le_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))]
      with n h hx
  have hk : 2 ≤ √(p.R n) * √(p.X n) :=
    calc
      _ ≤ p.B n * nearH p n :=
        (p.B_ge n).trans (le_mul_of_one_le_right (p.B_pos n).le (nearH_ge p n))
      _ ≤ _ := by rw [nearH_mul]; gcongr; exact h.1.upper
  have := (le_div_iff₀ (by linarith only [hk])).mp hx
  constructor <;> linarith only [this,hk]

/-- A common choice W along both graphs: all that remains for both
budgets, once that choice is made, is to check the log bound. -/
theorem budgets (hc : 8 ≤ C) {k} (hk : 1 ≤ k) :
    ∀ᶠ n in atTop,
      Real.log (C*p.X n) ≤ k * p.B n →
      Budget (p.R n) (nearL p n) (p.X n) C (k*p.B n) (nearH p n) (p.nearErr n) ∧
      Budget (p.R n) (p.X n) (p.X n) C (k*p.B n) (farH p n) (p.farErr n) := by
  filter_upwards [bands p hc, farH_ge p, p.B_tendsto.eventually (eventually_ge_atTop (200*k*C^4)),
    p.nearErr_tendsto.eventually (ge_mem_nhds zero_lt_one),
    p.farErr_tendsto.eventually (ge_mem_nhds zero_lt_one)]
    with n hb hfar hB hn hf
  intro hl
  have : 1 ≤ k*p.B n := one_le_mul_of_one_le_of_one_le hk (p.one_le_B n)
  refine ⟨⟨hb.1, this, (log_le_log (mul_pos hb.1.c0 hb.1.l0)
    (mul_le_mul_of_nonneg_left hb.1.upper hb.1.c0.le)).trans hl,
    nearH_ge .., nearH_le .., ?_, hn⟩,
    ⟨hb.2, this, hl, hfar.1, farH_le .., ?_, hf⟩⟩
  · have := p.B_pos n
    have := p.R_pos n
    rw [nearH, Plan.nearErr]
    field_simp
    linarith only [hB, p.B_pos n, le_self_pow₀ (p.one_le_B n) (by decide : 2 ≠ 0)]
  · have := p.B_pos n
    have := p.R_pos n
    have := p.X_pos n
    rw [Plan.farErr, sqrt_div (p.R_pos n).le,
      div_le_iff₀ (zero_lt_one.trans_le hfar.1)]
    calc
      _ = (200*k*C^4) * (p.B n * p.R n / 200) := by ring
      _ ≤ p.B n * (p.B n * p.R n / 200) := by gcongr
      _ = (p.B n^2 * (√(p.R n) / √(p.X n))/100) * (√(p.R n) * √(p.X n) / 2) := by
        field_simp
        rw [sq_sqrt (p.R_pos n).le]
        ring
      _ ≤ _ := by gcongr; exact (div_le_iff₀' (by norm_num)).mpr hfar.2

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Graph
