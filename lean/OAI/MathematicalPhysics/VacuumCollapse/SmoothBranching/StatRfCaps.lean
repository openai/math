module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Sharp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierSupport
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierLPDefs

/-!
# Slab frequency conventions

In Rf, even for an exact nonlinear evolution, the closing argument runs
on the projection to a finite band of frequencies, up to angular radii
of order `N^2`. This file fixes caps, dyad decomposition and support buffers.

* `fball r`: bracket ≤ r on vector-valued Fourier coordinates.
* `cap N`: the finite ball used to close at rendering frequency N.
  Larger than needed for a smooth low pass at N².
* `dyads N`: dyadic radii up to 8 N² for N ≥ 1. The LP decomposition
  on the cap requires no other radii.
* `ann M p`: frequency annulus. `buf M p` is a smooth buffer multiplier,
  one on that annulus and supported in a slight enlargement.

Also `radius`, the slowly growing radius parameter of the closure (Rf4–8).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace Stat.Rf

open Micro Ultra

variable {I : Type}

/-- Frequency ball. -/
def fball (r : ℝ) : Set (Λ 3 × I) :=
  { k | brk (freq k.1) ≤ r }

abbrev cap (N : ℝ) : Set (Λ 3 × I) := fball (3 * N ^ 2)

abbrev Capped (N : ℝ) (x : FSeq 3 I) : Prop := Supported (cap N) x

/-- Frequency annulus. -/
def ann (M p : ℝ) : Set (Λ 3 × I) :=
  { k | brk (freq k.1) ∈ Set.Icc (p / M) (M * p) }

theorem mem_fball {r : ℝ} {k : Λ 3 × I} :
    k ∈ fball r ↔ brk (freq k.1) ≤ r := Iff.rfl

theorem mem_ann {M p : ℝ} {k : Λ 3 × I} :
    k ∈ ann M p ↔ brk (freq k.1) ∈ Set.Icc (p / M) (M * p) := Iff.rfl

theorem fball_mono {r s : ℝ} (h : r ≤ s) : fball (I := I) r ⊆ fball s :=
  fun _ hk => (mem_fball.mp hk).trans h

theorem ann_subset_fball (M p : ℝ) : ann (I := I) M p ⊆ fball (M * p) :=
  fun _ hk => hk.2

theorem ann_mono {M M' p : ℝ} (hM : 0 < M) (h : M ≤ M') (hp : 0 ≤ p) :
    ann (I := I) M p ⊆ ann M' p :=
  fun _ hk => ⟨(div_le_div_of_nonneg_left hp hM h).trans hk.1,
    hk.2.trans (mul_le_mul_of_nonneg_right h hp)⟩

/-- Slowly growing closure radius. -/
def radius (N : ℝ) : ℝ := Real.log (Real.log (Real.log (Real.log N)))

/-- Weight measuring distance on frequency scales. -/
def wt (N p : ℝ) : ℝ := p / N + N / p

theorem wt_symm (N p : ℝ) : wt N p = wt p N := add_comm _ _

theorem wt_pos {N p : ℝ} (hN : 0 < N) (hp : 0 < p) : 0 < wt N p :=
  add_pos (div_pos hp hN) (div_pos hN hp)

theorem div_le_wt {N p : ℝ} (hN : 0 ≤ N) (hp : 0 ≤ p) : p / N ≤ wt N p :=
  le_add_of_nonneg_right (div_nonneg hN hp)

theorem one_le_wt {N p : ℝ} (hN : 0 < N) (hp : 0 < p) : 1 ≤ wt N p := by
  rcases le_total N p with h | h
  · exact ((one_le_div hN).mpr h).trans (div_le_wt hN.le hp.le)
  · rw [wt_symm]
    exact ((one_le_div hp).mpr h).trans (div_le_wt hp.le hN.le)

theorem wt_triangle {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (hr : 0 ≤ r) :
    wt p r ≤ wt p q * wt q r := by
  unfold wt
  rw [add_mul, mul_add, mul_add,
    mul_comm (q / p) (r / q), div_mul_div_cancel₀ hq.ne', div_mul_div_cancel₀ hq.ne']
  exact add_le_add (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))

/-! ### Dyads -/

/-- Floor binary logarithm (using zero for r < 1). -/
def binary (r : ℝ) : ℕ :=
  (exists_nat_pow_near (le_max_left 1 r) one_lt_two).choose

theorem binary_spec {r : ℝ} (hr : 1 ≤ r) :
    2 ^ binary r ≤ r ∧ r < 2 ^ (binary r + 1) := by
  have h : 2 ^ binary r ≤ max 1 r ∧ max 1 r < 2 ^ (binary r + 1) :=
    (exists_nat_pow_near (le_max_left 1 r) one_lt_two).choose_spec
  rwa [max_eq_right hr] at h

attribute [irreducible] binary

/-- Dyadic scales through r (and always 1). -/
def powers (r : ℝ) : Finset ℝ :=
  (Finset.range (binary r + 1)).image fun j => 2 ^ j

theorem mem_powers {r p : ℝ} (hr : 1 ≤ r) :
    p ∈ powers r ↔ (∃ j : ℕ, p = 2 ^ j) ∧ p ≤ r := by
  rw [powers, Finset.mem_image]
  simp_rw [Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, rfl⟩, (pow_le_pow_right₀ one_le_two (Nat.le_of_lt_succ hj)).trans
      (binary_spec hr).1⟩
  · rintro ⟨⟨j, rfl⟩, h⟩
    exact ⟨j, (pow_lt_pow_iff_right₀ one_lt_two).mp (h.trans_lt (binary_spec hr).2), rfl⟩

theorem one_le_of_mem_powers {r p : ℝ} (hp : p ∈ powers r) : 1 ≤ p := by
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hp
  exact one_le_pow₀ one_le_two

theorem one_mem_powers (r : ℝ) : 1 ∈ powers r :=
  Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _), pow_zero _⟩

theorem card_powers (r : ℝ) : (powers r).card = binary r + 1 := by
  rw [powers, Finset.card_image_of_injective, Finset.card_range]
  exact (pow_right_strictMono₀ one_lt_two).injective

theorem sum_powers {α : Type*} [AddCommMonoid α] (r : ℝ) (f : ℝ → α) :
    ∑ p ∈ powers r, f p = ∑ j ∈ Finset.range (binary r + 1), f (2 ^ j) :=
  Finset.sum_image (pow_right_strictMono₀ one_lt_two).injective.injOn

/-- Dyads at rendering frequency N. -/
abbrev dyads (N : ℝ) : Finset ℝ := powers (8 * N ^ 2)

theorem mem_dyads {N p : ℝ} (hN : 1 ≤ N) :
    p ∈ dyads N ↔ (∃ j : ℕ, p = 2 ^ j) ∧ p ≤ 8 * N ^ 2 :=
  mem_powers (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hN))

section

variable [Freq]

/-- A hyper-dyad for a rendering. -/
def Dyad (p : Hy ℝ) : Prop := Ev (p ∈ dyads Freq.N)

theorem Dyad.one_le {p : Hy ℝ} (h : Dyad p) : Ev (1 ≤ p) :=
  Ev.mono h fun h' => one_le_of_mem_powers h'

theorem Dyad.pos {p : Hy ℝ} (h : Dyad p) : Ev (0 < p) :=
  h.one_le.mono (zero_lt_one.trans_le ·)

theorem Dyad.spec {p : Hy ℝ} (h : Dyad p) :
    Ev ((∃ j : ℕ, p = 2 ^ j) ∧ p ≤ 8 * Freq.N ^ 2) := by
  filter_upwards [Freq.huge.one_lt, h] with _ hn hp
  exact (mem_dyads hn.le).mp hp

theorem Dyad.upper {p : Hy ℝ} (h : Dyad p) : Ev (p ≤ 8 * Freq.N ^ 2) :=
  h.spec.mono And.right

theorem Dyad.is_pow {p : Hy ℝ} (h : Dyad p) : Ev (∃ j : ℕ, p = 2 ^ j) :=
  h.spec.mono And.left

theorem dyad_one : Dyad 1 :=
  Ev.of_forall (one_mem_powers _)

theorem radius_huge [Later] : Huge 2 (radius Freq.N) :=
  Later.huge.log.log.log.log

end

/-! ### LP support -/

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.Supported.lpLow {n : ℕ} {S : Set (Λ n × I)}
    {x : FSeq n I} (h : Supported S x) (p : ℝ) : Supported S (lpLow p x) :=
  h.diag _

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.Supported.lpBand {n : ℕ} {S : Set (Λ n × I)}
    {x : FSeq n I} (h : Supported S x) (p : ℝ) : Supported S (lpBand p x) :=
  h.diag _

private theorem support_low {p : ℝ} (hp : 1 ≤ p) :
    Supported (fball (I := I) (3 * p)) (fun k => lpLowSym p (freq k.1)) := by
  intro k hk
  rw [Complex.ofReal_eq_zero]
  by_contra he
  have h1 := lpLowSym_support (zero_lt_one.trans_le hp) he
  exact hk ((brk_le_one_add_eucl _).trans (by linarith only [h1, hp]))

private theorem support_band {p : ℝ} (hp : 1 ≤ p) :
    Supported (ann (I := I) 3 p) (fun k => lpBandSym p (freq k.1)) := by
  intro k hk
  rw [Complex.ofReal_eq_zero]
  by_contra he
  obtain ⟨h1, h2⟩ := lpBandSym_brk hp he
  exact hk ⟨(show p / 3 ≤ p / 2 by linarith only [hp]).trans h1, h2⟩

theorem inSupp_lpLow {p : ℝ} (hp : 1 ≤ p) :
    InSupp (fball (I := I) (3 * p)) (lpLow p) :=
  inSupp_diagOp (support_low hp)

theorem outSupp_lpLow {p : ℝ} (hp : 1 ≤ p) :
    OutSupp (fball (I := I) (3 * p)) (lpLow p) :=
  outSupp_diagOp (support_low hp)

theorem supported_lpLow {p : ℝ} (hp : 1 ≤ p) (x : FSeq 3 I) :
    Supported (fball (3 * p)) (lpLow p x) :=
  (outSupp_lpLow hp).write x

theorem inSupp_lpBand {p : ℝ} (hp : 1 ≤ p) :
    InSupp (ann (I := I) 3 p) (lpBand p) :=
  inSupp_diagOp (support_band hp)

theorem outSupp_lpBand {p : ℝ} (hp : 1 ≤ p) :
    OutSupp (ann (I := I) 3 p) (lpBand p) :=
  outSupp_diagOp (support_band hp)

theorem supported_lpBand {p : ℝ} (hp : 1 ≤ p) (x : FSeq 3 I) :
    Supported (ann 3 p) (lpBand p x) :=
  (outSupp_lpBand hp).write x

theorem capped_lpLow {N : ℝ} (hN : 1 ≤ N) (x : FSeq 3 I) :
    Capped N (lpLow (N ^ 2) x) :=
  supported_lpLow (one_le_pow₀ hN) x

theorem lpLow_eqOn {p : ℝ} (hp : 0 < p) (x : FSeq 3 I) :
    Set.EqOn (lpLow p x) x (fball p) := by
  intro k hk
  rw [lpLow_apply, lpLowSym_eq_one hp ((eucl_le_brk _).trans hk), Complex.ofReal_one, one_mul]

theorem lpLow_eq {p : ℝ} (hp : 0 < p) {x : FSeq 3 I} (hx : Supported (fball p) x) :
    lpLow p x = x :=
  (hx.lpLow _).ext hx (lpLow_eqOn hp x)

theorem sum_powers_lpBand (r : ℝ) :
    ∑ p ∈ powers r, lpBand p = (lpLow (2 ^ binary r) : FOp 3 I I) := by
  rw [sum_powers, lpBand_sum]

theorem sum_powers_lpBand_eq {r : ℝ} (hr : 1 ≤ r)
    {x : FSeq 3 I} (hx : Supported (fball (r / 2)) x) :
    ∑ p ∈ powers r, lpBand p x = x := by
  rw [← LinearMap.sum_apply, sum_powers_lpBand]
  refine lpLow_eq (by positivity) (hx.mono (fball_mono ?_))
  rw [div_le_iff₀ zero_lt_two, ← pow_succ]
  exact (binary_spec hr).2.le

theorem sum_dyads_lpBand {N : ℝ} (hN : 1 ≤ N) {x : FSeq 3 I} (hx : Capped N x) :
    ∑ p ∈ dyads N, lpBand p x = x :=
  sum_powers_lpBand_eq (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hN))
    (hx.mono (fball_mono (by linarith only [sq_nonneg N])))

theorem lpBand_eq_zero {N p : ℝ} (hN : 1 ≤ N) (hp : 8 * N ^ 2 < p)
    {x : FSeq 3 I} (hx : Capped N x) : lpBand p x = 0 := by
  have h1 : 1 ≤ p :=
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hN)).trans hp.le
  funext k
  rw [lpBand_apply, Pi.zero_apply]
  by_cases hk : k ∈ cap N
  · refine mul_eq_zero_of_left (Complex.ofReal_eq_zero.mpr ?_) _
    by_contra he
    have h : p / 2 ≤ 3 * N ^ 2 := (lpBandSym_brk h1 he).1.trans hk
    linarith only [sq_nonneg N, hp, h]
  · rw [hx _ hk, mul_zero]

/-! ### Smooth buffers -/

def bufSym (M p : ℝ) (ξ : V 3) : ℝ :=
  if 4 * M < p then lpLowSym (M * p) ξ - lpLowSym (p / (4 * M)) ξ
  else lpLowSym (M * p) ξ

/-- Smooth multiplier equal to one on `ann M p` and supported in
`ann (4 * M) p`, for M,p ≥ 1. -/
def buf (M p : ℝ) : FOp 3 I I :=
  diagOp fun k => bufSym M p (freq k.1)

theorem buf_apply (M p : ℝ) (x : FSeq 3 I) (k : Λ 3 × I) :
    buf M p x k = ↑(bufSym M p (freq k.1)) * x k := rfl

theorem buf_def (M p : ℝ) :
    (buf M p : FOp 3 I I) =
    if 4 * M < p then lpLow (M * p) - lpLow (p / (4 * M))
    else lpLow (M * p) := by
  split
  · unfold buf lpLow
    rw [← map_sub]
    congr 1
    funext k
    rw [Pi.sub_apply, bufSym, ite_eq_left ‹_›, Complex.ofReal_sub]
  · unfold buf lpLow
    congr 1
    funext k
    rw [bufSym, ite_eq_right ‹_›]

theorem abs_bufSym_le_one (M p : ℝ) (ξ : V 3) : |bufSym M p ξ| ≤ 1 := by
  unfold bufSym
  split
  · rw [abs_sub_le_iff]
    exact ⟨sub_le_self _ (lpLowSym_nonneg ..) |>.trans (lpLowSym_le_one ..),
      sub_le_self _ (lpLowSym_nonneg ..) |>.trans (lpLowSym_le_one ..)⟩
  · rw [abs_of_nonneg (lpLowSym_nonneg ..)]
    exact lpLowSym_le_one ..

section

variable {M p : ℝ} (hM : 1 ≤ M) (hp : 1 ≤ p)

include hM hp

theorem bufSym_one {ξ : V 3} (h : brk ξ ∈ Set.Icc (p / M) (M * p)) :
    bufSym M p ξ = 1 := by
  have h1 := zero_lt_one.trans_le hM
  have h2 := zero_lt_one.trans_le hp
  rw [bufSym, lpLowSym_eq_one (mul_pos h1 h2) ((eucl_le_brk _).trans h.2)]
  split
  next e =>
    rw [lpLowSym_eq_zero (by positivity), sub_zero]
    have hl := h.1.trans (brk_le_one_add_eucl _)
    rw [div_mul_eq_div_div_swap]
    linarith only [hl, (lt_div_iff₀ h1).mpr e]
  · rfl

theorem bufSym_support {ξ : V 3} (h : bufSym M p ξ ≠ 0) :
    brk ξ ∈ Set.Icc (p / (4 * M)) (4 * M * p) := by
  have h1 := zero_lt_one.trans_le hM
  have h2 := zero_lt_one.trans_le hp
  have h3 := one_le_mul_of_one_le_of_one_le hM hp
  have hg : p / (4 * M) ≤ M * p :=
    (div_le_self h2.le (one_le_mul_of_one_le_of_one_le (by norm_num) hM)).trans
      (le_mul_of_one_le_left h2.le hM)
  constructor
  · by_cases e : 4 * M < p
    · by_contra! hc
      have hl := (eucl_le_brk ξ).trans hc.le
      exact h (by rw [bufSym, ite_eq_left e, lpLowSym_eq_one (mul_pos h1 h2) (hl.trans hg),
          lpLowSym_eq_one (by positivity) hl, sub_self])
    · refine ((div_le_one (by positivity)).mpr (not_lt.mp e)).trans ?_
      apply le_of_sq_le_sq _ (brk_pos _).le
      rw [one_pow, brk_sq_eucl]
      exact le_add_of_nonneg_right (sq_nonneg _)
  · by_contra! hc
    have hhi : 2 * (M * p) ≤ eucl ξ := by
      rw [mul_assoc] at hc
      linarith only [hc, h3, brk_le_one_add_eucl ξ]
    apply h
    rw [bufSym, lpLowSym_eq_zero (mul_pos h1 h2) hhi]
    rw [lpLowSym_eq_zero (by positivity) ((mul_le_mul_of_nonneg_left hg zero_le_two).trans hhi),
      sub_zero, ite_self]

attribute [irreducible] bufSym

theorem buf_eqOn (x : FSeq 3 I) :
    Set.EqOn (buf M p x) x (ann M p) := by
  intro k hk
  rw [buf_apply, bufSym_one hM hp hk, Complex.ofReal_one, one_mul]

theorem buf_eq {x : FSeq 3 I} (hx : Supported (ann M p) x) : buf M p x = x :=
  (hx.diag _).ext hx (buf_eqOn hM hp x)

private theorem support_buf :
    Supported (ann (I := I) (4 * M) p) (fun k => bufSym M p (freq k.1)) := by
  intro k hk
  rw [Complex.ofReal_eq_zero]
  exact not_ne_iff.mp fun he => hk (bufSym_support hM hp he)

theorem inSupp_buf : InSupp (ann (I := I) (4 * M) p) (buf M p) :=
  inSupp_diagOp (support_buf hM hp)

theorem outSupp_buf : OutSupp (ann (I := I) (4 * M) p) (buf M p) :=
  outSupp_diagOp (support_buf hM hp)

theorem supported_buf (x : FSeq 3 I) :
    Supported (ann (4 * M) p) (buf M p x) :=
  (outSupp_buf hM hp).write x

end

end Stat.Rf

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
