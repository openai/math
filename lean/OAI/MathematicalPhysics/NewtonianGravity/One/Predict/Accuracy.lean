module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Predict.Plan
public import OAI.MathematicalPhysics.NewtonianGravity.PowerBound
import OAI.MathematicalPhysics.NewtonianGravity.Est

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Predict
open Set Filter
open Three (Dim Knobs)

variable {D : Dim} {r : ℕ} {d : Design D r} {x : World d}

/-! ## Elementary exponent accounting -/

abbrev P (a : ℝ) : ℝ := 2 ^ a

lemma pb : PowBase 2 1 := ⟨one_lt_two, Real.rpow_one _ |>.symm |>.le⟩

lemma P_pos (a : ℝ) : 0 < P a := Real.rpow_pos_of_pos zero_lt_two a

lemma pm {a b} (h : a ≤ b) : P a ≤ P b := Real.rpow_le_rpow_of_exponent_le one_le_two h

namespace Design
variable (d)

/-- Rate used for the slowest estimates. -/
def σ := (d.H : ℝ)⁻¹

lemma tiny : d.σ ≤ d.A / 1000000 := by
  rw [← show (10 : ℝ) ^ 6 = 1000000 from by norm_num]
  exact d.enough.tiny

lemma H_pos : 0 < d.H := d.enough.pos

lemma σ_pos : 0 < d.σ := inv_pos.mpr (Nat.cast_pos.mpr d.H_pos)

lemma one : d.σ * d.H = 1 := inv_mul_cancel₀ (Nat.cast_pos.mpr d.H_pos).ne'

lemma σ_le : d.σ ≤ 1 := by est +full [d.tiny, d.slow]

lemma A_le : d.A ≤ 0.01 := by est +full [d.slow]

lemma decay (j : ℕ) :
    |d.ρ ^ j| ≤ P (-100 * (d.σ * j)) := by
  have e : |d.ρ| ≤ P (-100 * d.σ * d.t.l) := by
    rw [abs_of_pos d.ρ_mem.1]; exact d.enough.decay
  have t : (1 : ℝ) ≤ d.t.l := by exact_mod_cast d.step
  power_bound pb [e]
  est [t, d.σ_pos]

end Design

namespace World
variable (x)

def τ (i : ℤ) : ℝ := d.A * x.song.n i

def N : ℝ := d.σ * x.n₀

lemma τ_nonneg (i) : 0 ≤ x.τ i := mul_nonneg d.A_pos.le (Nat.cast_nonneg _)

lemma on_depth (i) : (x.n₀ : ℝ) ≤ x.song.n i := Nat.cast_le.mpr (x.n₀_le i)

lemma center_le (i) : x.τ 0 ≤ x.τ i :=
  mul_le_mul_of_nonneg_left (x.on_depth i) d.A_pos.le

lemma slow (i) : x.τ i ≤ 0.01 * x.song.n i :=
  mul_le_mul_of_nonneg_right d.A_le (Nat.cast_nonneg _)

lemma finer (i) : d.σ * x.song.n i ≤ (x.τ i) / 1000000 := by
  rw [τ]; est [d.tiny]

lemma tiny (i) : x.N ≤ (x.τ i) / 1000000 :=
  (mul_le_mul_of_nonneg_left (x.on_depth i) d.σ_pos.le).trans (x.finer i)

lemma N_le : x.N ≤ x.n₀ :=
  mul_le_of_le_one_left (Nat.cast_nonneg _) d.σ_le

lemma pay_low (i) : x.τ i ≤ x.low i := Nat.le_ceil _

lemma low_bound (i) : (x.low i : ℝ) < x.τ i + 1 :=
  Nat.ceil_lt_add_one (x.τ_nonneg i)

lemma low_le (i) : x.low i ≤ x.song.n i := Nat.ceil_le.mpr (by change x.τ i ≤ _; est [x.slow i])

lemma pay_mass (i) : 1.04 * x.τ i ≤ d.k.massBits (x.song.n i) := by
  rw [τ, ← mul_assoc]; exact Nat.le_ceil _

lemma L (i : ℤ) (b : ℝ) : x.song.L i ^ (b * d.k.A) = P (b * x.τ i) := by
  rw [Song.L, ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  rw [mul_comm, mul_assoc]; rfl

lemma read (i : ℤ) : Model.readCost x.song d.k i = P (0.005 * x.τ i) :=
  x.L i _

lemma bits_ge (s : ℕ) : (200 : ℝ) * s ≤ x.bits s := by
  exact_mod_cast Nat.mul_le_mul_left 200 (le_max_right x.vault s)

lemma bits_vault (s) : (200 : ℝ) * x.n₀ ≤ x.bits s := by
  have le : x.n₀ ≤ x.vault := Nat.le_mul_of_pos_left _ (by decide)
  exact_mod_cast Nat.mul_le_mul_left 200 (le.trans (le_max_left _ s))

lemma mass_err (s) : ‖x.mass s - d.m‖ ≤ P (-(x.bits s : ℝ)) :=
  (x.mass_error s).trans (by power_bound pb; est)

end World

namespace World
variable (x)

/-- Basic numerical conditions, used throughout. -/
structure Primed : Prop where
  theme : x.song.toTheme = d.t
  big : 1000 ≤ x.song.c
  deep : 1000 ≤ x.N
  C : |d.C| ≤ P x.N
  C₀ : |d.C₀| ≤ P x.N
  tri : |Tri.cost d.C₀| ≤ P x.N
  geo : |(1 - P (-d.σ))⁻¹| ≤ P x.N
  small : P (-x.N) ≤ d.δ
  mass_min (i) : P (-x.N) ≤ d.m i
  header (i) : (x.header i).Fits (x.song.n i)
  bounds : d.M.Bounds x.song d.m d.k d.δ d.C d.ρ d.C₀ d.ρ₀

def coarse (i : ℤ) : Wide D :=
  (d.M.rule (d.M.site x.song i)).coarse (x.song.n i) (x.header i)

structure Ready : Prop extends Primed x where
  full (y i) : ‖x.full y i - d.M.target x.song i‖ ≤ d.δ
  coarse (i) : ‖x.coarse i - d.M.target x.song i‖ ≤ d.δ
  error (y i) : ‖x.full y i - x.coarse i‖ ≤ P (-0.1 * x.τ i)
  shift (y z i) : ‖x.full y i - x.full z i‖ ≤ P (-1.1 * x.τ i)

end World

namespace Design
variable (d)

lemma primed : ∀ᶠ x in d.worlds, x.Primed := by
  have lim : Tendsto World.N d.worlds atTop :=
    (tendsto_natCast_atTop_atTop.comp d.tends_n₀).const_mul_atTop d.σ_pos

  have grow : Tendsto (fun x => P x.N) d.worlds atTop := by
    simp only [P, Real.rpow_def_of_pos zero_lt_two]
    exact Real.tendsto_exp_atTop.comp (lim.const_mul_atTop (Real.log_pos one_lt_two))
  have zero : Tendsto (fun x => P (-x.N)) d.worlds (nhds 0) := by
    simp only [P, Real.rpow_neg zero_le_two]
    exact grow.inv_tendsto_atTop
  have lo (b : ℝ) := tendsto_atTop.mp grow |b|
  have hi : ∀ᶠ x in d.worlds, ∀ i, P (-x.N) ≤ d.m i :=
    eventually_all.mpr fun i => zero.eventually (ge_mem_nhds (d.m_pos i))
  filter_upwards [d.theme, tendsto_atTop.mp d.tends_c 1000, tendsto_atTop.mp lim 1000,
    lo d.C, lo d.C₀, lo (Tri.cost d.C₀), lo (1 - P (-d.σ))⁻¹,
    zero.eventually (ge_mem_nhds d.δ_pos), hi, d.headers, d.tendsto_song.eventually d.bounds]
  exact fun _ a b c e f g h j k l m => ⟨a, b, c, e, f, g, h, j, k, l, m⟩

end Design

namespace World.Primed
variable (h : x.Primed)
include h

lemma step_eq : x.song.l = d.t.l := congrArg Theme.l h.theme

lemma step : 1 ≤ x.song.l := h.step_eq.symm ▸ d.step

lemma n₀_pos : 0 < x.n₀ := Nat.cast_pos (α := ℝ) |>.mp (by est [x.N_le, h.deep])

lemma mass_err_lt (s) : ‖x.mass s - d.m‖ < P (-x.N) := by
  power_bound pb [x.mass_err s]
  est [x.bits_vault s, h.deep, x.N_le]

lemma mass_ok (s) : ‖x.mass s - d.m‖ ≤ d.δ := (h.mass_err_lt s).le.trans h.small

lemma mass_pos (s) : (x.mass s).Pos := by
  intro i
  have lt : |x.mass s i - d.m i| < d.m i :=
    (norm_le_pi_norm _ i).trans_lt ((h.mass_err_lt s).trans_le (h.mass_min i))
  est [lt]

end World.Primed

/-! ## Accuracy and fit of mass words -/

private lemma fraction {a b A B m ε : ℝ}
    (hm : 0 < m) (hA : m ≤ A) (pos : 0 < b) (lt : b < B)
    (err : |b - a| ≤ ε) (total : |B - A| ≤ 3 * ε) :
    b / B ∈ Ioo 0 1 ∧ |b / B - a / A| ≤ 4 * ε / m := by
  have hp := pos.trans lt
  have ok : 0 < b / B ∧ b / B < 1 :=
    ⟨div_pos pos hp, (div_lt_one hp).mpr lt⟩
  refine ⟨ok, ?_⟩
  have e : b / B - a / A = ((b - a) - (b / B) * (B - A)) / A := by est [hp, hm, hA]
  rw [e]
  rw [abs_div, abs_of_pos (hm.trans_le hA)]
  refine div_le_div₀ (by est [err]) ?_ hm hA
  generalize b / B = r at *
  est [ok, err, total]

private lemma total_err (a b : Mass (Fin 3)) {ε : ℝ}
    (err : ∀ i, |b i - a i| ≤ ε) : |b.total - a.total| ≤ 3 * ε := by
  simp only [Mass.total, Mass.weight, Fin.sum_univ_three]
  est [err 0, err 1, err 2]

private lemma triple (a b : Mass (Fin 3)) {m ε : ℝ}
    (err : ∀ i, |b i - a i| ≤ ε) (hm : 0 < m) (min : ∀ i, m ≤ a i) (pos : b.Pos)
    {i} (which : i = 0 ∨ i = 1) :
    b i / b.total ∈ Ioo 0 1 ∧ |b i / b.total - a i / a.total| ≤ 4 * ε / m := by
  refine fraction hm ?_ (pos i) ?_ (err i) (total_err _ _ err)
  · rw [Mass.total, Mass.weight, Fin.sum_univ_three]
    est [hm, min 0, min 1, min 2]
  · rw [Mass.total, Mass.weight, Fin.sum_univ_three]
    rcases which with rfl | rfl <;> est [pos 0, pos 1, pos 2]

private lemma digit {b : ℝ} (ok : b ∈ Ioo 0 1) (n : ℕ) :
    (⌊2 ^ n * b⌋₊).size ≤ n ∧ |(⌊2 ^ n * b⌋₊ : ℝ) / 2 ^ n - b| ≤ ((2 : ℝ) ^ n)⁻¹ := by
  have p : 0 < (2 : ℝ) ^ n := pow_pos zero_lt_two _
  have q := (mul_pos p ok.1).le
  constructor
  · rw [Nat.size_le, Nat.floor_lt q, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_lt_of_lt_one_right p ok.2
  · est [p, Nat.floor_le q, Nat.lt_floor_add_one (2 ^ n * b)]

private lemma digit_err {a b ε : ℝ} (near : b ∈ Ioo 0 1 ∧ |b - a| ≤ ε)
    (n : ℕ) {w} (le : ((2 : ℝ) ^ n)⁻¹ + ε ≤ w) :
    (⌊2 ^ n * b⌋₊).size ≤ n ∧ |(⌊2 ^ n * b⌋₊ : ℝ) / 2 ^ n - a| ≤ w :=
  let ⟨fit, e⟩ := digit near.1 n
  ⟨fit, (abs_sub_le _ b _).trans ((add_le_add e near.2).trans le)⟩

namespace World.Primed
variable (h : x.Primed)
include h

private lemma accuracy (i) :
    ((2 : ℝ) ^ d.k.massBits (x.song.n i))⁻¹ +
      4 * P (-(x.bits (x.low i) : ℝ)) / P (-x.N) ≤
    x.song.L i ^ (-1.0399 * d.k.A) := by
  rw [x.L]
  power_bound pb
  est [h.deep, x.tiny i, x.pay_mass i, x.pay_low i, x.bits_ge (x.low i)]

lemma setting (i yaw) :
    (x.setting i yaw).Fits d.k (x.song.n i) ∧
    dist ((x.setting i yaw).mass d.k (x.song.n i)) (d.M.ratios x.song i d.m) ≤
      x.song.L i ^ (-1.0399 * d.k.A) := by
  let f := d.M.triple (d.M.site x.song i)
  let a : Mass (Fin 3) := d.m ∘ f
  let b : Mass (Fin 3) := x.mass (x.low i) ∘ f
  have err (j) : |b j - a j| ≤ P (-(x.bits (x.low i) : ℝ)) :=
    (norm_le_pi_norm _ (f j)).trans (x.mass_err _)
  have pos : b.Pos := fun j => h.mass_pos _ (f j)

  have near j (which : j = 0 ∨ j = 1) :=
    digit_err (triple a b err (P_pos _) (fun k => h.mass_min (f k)) pos which)
      _ (h.accuracy i)
  obtain ⟨fit0, d0⟩ := near 0 (.inl rfl)
  obtain ⟨fit1, d1⟩ := near 1 (.inr rfl)
  have yaw_ok : (yaw % 2 ^ x.low i).size ≤ x.low i :=
    Nat.size_le.mpr (Nat.mod_lt _ (Nat.two_pow_pos _))
  exact ⟨⟨h.header i, fit0, fit1, yaw_ok⟩, max_le d0 d1⟩

lemma fits (i yaw) : (x.setting i yaw).Fits d.k (x.song.n i) :=
  (h.setting i yaw).1

end World.Primed

/-! ## Placement estimates and readiness -/

namespace Design
variable (d)

lemma uniform {F : Option D.Ext → ℕ → Prop}
    (h : ∀ site, ∀ᶠ n in atTop, F site n) :
    ∀ᶠ x in d.worlds, ∀ i, F (d.M.site x.song i) (x.song.n i) := by
  obtain ⟨n, h⟩ := eventually_atTop.mp (eventually_all.mpr h)
  exact (tendsto_atTop.mp d.tends_n₀ n).mono fun x le i =>
    h _ (le.trans (x.n₀_le i)) _

lemma close (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x in d.worlds, ∀ y i, ‖x.full y i - d.M.target x.song i‖ ≤ ε := by
  filter_upwards [d.primed, d.uniform (fun s => (d.valid.place s).close_full ε hε)]
    with x h near
  exact fun y i => (pi_norm_le_iff_of_nonneg hε.le).mpr (near i _ (h.fits _ (y i)))

lemma ready : ∀ᶠ x in d.worlds, x.Ready := by
  filter_upwards [d.primed, d.close _ d.δ_pos,
    d.uniform (fun s => (d.valid.place s).close_coarse _ d.δ_pos),
    d.uniform (fun s => (d.valid.place s).error),
    d.uniform (fun s => (d.valid.place s).yaw)] with x h cl cc err shift
  refine ⟨h, cl, ?_, ?_, ?_⟩
  · exact fun i => (pi_norm_le_iff_of_nonneg d.δ_pos.le).mpr (cc i _ (h.header i))
  · intro y i
    rw [pi_norm_le_iff_of_nonneg (P_pos _).le, ← x.L]
    exact err i _ (h.fits i (y i))
  · intro y z i
    rw [pi_norm_le_iff_of_nonneg (P_pos _).le, ← x.L]
    exact shift i _ _ (h.fits i (y i)) (h.fits i (z i)) rfl rfl rfl

end Design

namespace World.Ready
variable (h : x.Ready)
include h

lemma wide (s y i) : ‖x.wide s y i - d.M.target x.song i‖ ≤ d.δ := by
  rw [World.wide]
  split
  · exact h.full y i
  · exact h.coarse i

lemma adm (s y e) {p} (box : ‖p‖ ≤ 1) (z) :
    d.M.Admits x.song d.m d.δ e (arg e (x.mass s) (x.wide s y) p z) :=
  ⟨h.mass_ok _, box, h.wide .., h.wide ..⟩

lemma adm_true (y e) {p} (box : ‖p‖ ≤ 1) (z) :
    d.M.Admits x.song d.m d.δ e (arg e d.m (x.full y) p z) :=
  ⟨show ‖d.m - d.m‖ ≤ d.δ by rw [sub_self, norm_zero]; exact d.δ_pos.le,
    box, h.full .., h.full ..⟩

lemma center (s) {p} (box : ‖p‖ ≤ 1) (z) :
    Model.AtCenter d.m d.δ (x.mass s, p, z) :=
  ⟨h.mass_ok _, box⟩

end World.Ready

/-! ## Stages and budgets -/

namespace World
variable (x)

/-- Focus exponent when predicting a yaw at i. -/
def focus (i : ℤ) := 0.98 * x.τ i

lemma yaw_le (i) : x.yawBudget i ≤ x.song.n i :=
  max_le (x.n₀_le i) (x.low_le i)

lemma τ_le_yaw (i) : x.τ i ≤ x.yawBudget i :=
  (x.pay_low i).trans (Nat.cast_le.mpr (le_max_right _ _))

lemma n_le_H_yaw (i) : x.song.n i ≤ d.H * x.yawBudget i := by
  have : (x.song.n i : ℝ) ≤ d.H * x.yawBudget i := by
    est [x.finer i, x.τ_le_yaw i, d.one]
  exact_mod_cast this

lemma τ_le {i k : ℤ} (le : i.natAbs ≤ k.natAbs) : x.τ i ≤ x.τ k :=
  mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (x.depth_mono le)) d.A_pos.le

namespace Primed
variable {x} (h : x.Primed)
include h

lemma close {i k : ℤ} (le : i.natAbs ≤ k.natAbs + 1) : x.focus i ≤ x.τ k := by
  have : 98 * x.song.n i ≤ 100 * x.song.n k := by
    rw [Song.n, Song.n, Nat.mul_left_comm, Nat.mul_left_comm 100]
    apply Nat.mul_le_mul_left
    rw [Song.h, Song.h]
    have := h.big
    omega
  have : (98 : ℝ) * x.song.n i ≤ 100 * x.song.n k := by exact_mod_cast this
  rw [focus, τ, τ]
  est [this, d.A_pos]

private lemma stage_lt (i) (j : ℕ) :
    x.stage i < j ↔ 100 * x.τ i < j * x.τ 0 := by
  rw [stage, Nat.div_lt_iff_lt_mul h.n₀_pos, τ, τ, mul_left_comm, mul_left_comm (j : ℝ),
    mul_lt_mul_iff_right₀ d.A_pos]
  norm_cast

lemma stage_frozen (i) (lt : x.τ i < 3 * x.n₀) : x.stage i < d.stages := by
  have lo : 300 ≤ d.stages * d.A := (div_le_iff₀ d.A_pos).mp (Nat.le_ceil _)
  rw [h.stage_lt]
  have : x.τ 0 = d.A * x.n₀ := rfl
  rw [this]
  est [lo, lt]

lemma stage_focus (i k) (lt : x.τ k < x.focus i) : x.stage k < x.stage i := by
  have e := (h.stage_lt i (x.stage i + 1)).mp (Nat.lt_succ_self _)
  rw [Nat.cast_add, Nat.cast_one] at e
  rw [focus] at lt
  rw [h.stage_lt]
  est [lt, e, x.center_le i, x.τ_nonneg i]

lemma early_focus {i} (lt : x.stage i < d.stages) :
    x.focus i ≤ 3 * x.n₀ := by
  have hi : (d.stages : ℝ) < 300 / d.A + 1 :=
    Nat.ceil_lt_add_one (by est [d.A_pos])
  have bound : d.stages * d.A ≤ 301 := by est [hi, d.A_pos, d.A_le]
  rw [h.stage_lt, show x.τ 0 = d.A * x.n₀ from rfl] at lt
  rw [focus]; est [lt, bound]

lemma early_budget {i} (lt : x.stage i < d.stages) :
    x.yawBudget i ≤ 4 * x.n₀ := by
  have hi := h.early_focus lt
  rw [focus] at hi
  refine max_le (Nat.le_mul_of_pos_left _ (by decide)) (Nat.ceil_le.mpr ?_)
  rw [Nat.cast_mul, Nat.cast_ofNat]
  change x.τ i ≤ _
  est [hi]

end Primed
end World

/-! ## Slow exponents -/

namespace World
variable (x)

/-- Time on either half measured outward in bits. -/
def time (j : ℕ) : ℝ := x.song.n j

lemma time_expr (j) :
    x.time j = x.song.l * ((x.song.c : ℝ) + j) := by
  rw [time, Song.n, Song.h, Int.natAbs_natCast, Nat.cast_mul, Nat.cast_add]

lemma time_zero : x.time 0 = x.n₀ := rfl

lemma le_time {k : ℤ} {j} (le : k.natAbs ≤ j) :
    (x.song.n k : ℝ) ≤ x.time j :=
  Nat.cast_le.mpr (x.depth_mono (by rwa [Int.natAbs_natCast]))

lemma time_mono : Monotone x.time := fun _ _ le =>
  x.le_time (by rwa [Int.natAbs_natCast])

/-- The slow exponent governing contractions. -/
def slowTime (j : ℕ) := d.σ * x.time j

lemma monetize (j) : x.slowTime j * d.H = x.time j := by
  rw [slowTime, mul_right_comm, d.one, one_mul]

lemma slow_mono : Monotone x.slowTime :=
  fun _ _ le => mul_le_mul_of_nonneg_left (x.time_mono le) d.σ_pos.le

lemma slow_deep (j) : x.N ≤ x.slowTime j :=
  x.slow_mono (Nat.zero_le _)

namespace Primed
variable {x} (h : x.Primed)
include h

lemma index (j : ℕ) : d.σ * j ≤ x.slowTime j :=
  mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (le_trans (by rw [Int.natAbs_natCast]; exact Nat.le_add_left ..)
      (x.fit_depth h.step j))) d.σ_pos.le

lemma endpoint (j : ℕ) (i : ℤ) (le : j ≤ i.natAbs) :
    d.σ * j ≤ x.τ i / 1000000 := by
  have k := (le.trans (Nat.le_add_left ..)).trans (x.fit_depth h.step i)
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr k) d.σ_pos.le).trans (x.finer i)

lemma small_decay (j) :
    |d.ρ ^ (x.song.c + j)| ≤ P (-100 * x.slowTime j) := by
  have e : |d.ρ| ≤ P (-100 * d.σ * d.t.l) := by
    rw [abs_of_pos d.ρ_mem.1]; exact d.enough.decay
  power_bound pb [e]
  rw [Nat.cast_add, slowTime, x.time_expr, h.step_eq]
  est

lemma center_decay :
    |d.ρ₀ ^ x.song.c| ≤ P (-100 * x.N) := by
  have e : |d.ρ₀| ≤ P (-100 * d.σ * d.t.l) := by
    rw [abs_of_pos d.ρ₀_mem.1]; exact d.enough.center
  power_bound pb [e]
  rw [N, x.zero, h.step_eq, Nat.cast_mul]
  est

end Primed
end World

namespace World

/-! ## Bounds for the solver -/

variable {p q : Duo} {y z : Trial}

private lemma same {E : Type*} [SeminormedAddCommGroup E] {c : ℝ} (hc : 0 ≤ c) (u : E) :
    ‖u - u‖ ≤ c := by rw [sub_self, norm_zero]; exact hc

private lemma both {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {u v : E} {r s : F} {c : ℝ} (e : ‖u - v‖ ≤ c) (f : ‖r - s‖ ≤ c) :
    ‖(u, r) - (v, s)‖ ≤ c := max_le e f

abbrev exactInc (x : World d) (y : Trial) (p : Duo) (a : Side) :=
  d.M.increments x.song d.m (x.full y) p a

def lip (x : World d) (j : ℕ) := d.C * d.ρ ^ (x.song.c + j)

lemma lip_pos (x : World d) (j) : 0 < x.lip j := mul_pos d.C_pos (pow_pos d.ρ_mem.1 _)

def fee (x : World d) (j : ℕ) := P (-50 * x.slowTime j)

namespace Ready
variable (h : x.Ready)
include h

/-- Geometric cost overhead N bits. -/
lemma cost {j} {w : ℕ → ℝ} (Z : ℝ)
    (b : ∀ i, j ≤ i → w i ≤ P (Z - d.σ * i))
    {Y} (budget : Z + x.N ≤ Y) :
    Green.Cost j w (P Y) := by
  have lt : P (-d.σ) < 1 := by power_bound pb; est [d.σ_pos]
  have g := ((Green.Cost.geometric (P_pos _).le lt).tail j).mul_right (P_pos Z).le
  apply Green.Cost.weaken (g.mono ?_)
  · power_bound pb [h.geo]
    est [budget]
  · intro i hi
    refine (b i hi).trans ?_
    power_bound pb
    est

lemma fee_small (j) : x.fee j ≤ 1 / 2 := by
  rw [fee]
  power_bound pb
  · exact zero_lt_two
  · est [h.deep, x.slow_deep j]

lemma fee_cost (j) : Green.Cost j x.lip (x.fee j) := by
  apply h.cost (-60 * x.slowTime j)
  · intro i le
    rw [lip]
    power_bound pb [h.C, h.small_decay i]
    est [x.slow_mono le, x.slow_deep j, h.deep, h.index i]
  · est [x.slow_deep j, h.deep]

lemma lip_eq (y a i) (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) {u v : Duo} {b}
    (dp : ‖p - q‖ ≤ b) (du : ‖u - v‖ ≤ b) :
    ‖x.exactInc y p a i u - x.exactInc y q a i v‖ ≤ x.lip i * b :=
  (h.bounds.small _ _ _ (h.adm_true y ⟨a, i⟩ hp u) (h.adm_true y _ hq v) rfl rfl).trans
    (mul_le_mul_of_nonneg_left (both (same ((norm_nonneg _).trans dp) _) (both dp du))
      (x.lip_pos i).le)

lemma decays (y) (hp : ‖p‖ ≤ 1) (a i u) :
    ‖x.exactInc y p a i u‖ ≤ P (x.N - 100 * (d.σ * i)) := by
  refine (h.bounds.decay _ _ (h.adm_true y ⟨a, i⟩ hp u) rfl).trans ?_
  change d.C * d.ρ ^ i ≤ _
  power_bound pb [h.C, d.decay i]
  est

lemma green (y) (hp : ‖p‖ ≤ 1) (a) :
    Green.Bounds (d.M.U x.song a) (x.exactInc y p a) (P (2 * x.N)) x.lip where
  Upos := h.bounds.positive a
  mono := h.bounds.mono a
  cost u := h.cost x.N
    (fun _ _ => (h.decays y hp a _ _).trans (pm (by est [d.σ_pos]))) (by est)
  lip_nonneg i := (x.lip_pos i).le
  change i u v := h.lip_eq y a i hp hp (same (norm_nonneg _) _) le_rfl
  small := (h.fee_cost 0).weaken (h.fee_small 0)

end Ready

/-! ## Basic comparison -/

/-- Hypotheses for comparing the exact solution at pose p with a trial
at pose q. We ask for accuracy V on the tail starting at j. -/
structure Probe (x : World d) (V : ℝ) (j s : ℕ) (y z : Trial) (p q : Duo) : Prop
    extends Ready x where
  lo : 1000 * x.N ≤ V
  pay : V ≤ 5 * s
  early : V ≤ 5 * x.time j
  agree (k) : j ≤ k.natAbs → y k = z k ∨ V ≤ 1.09 * x.τ k
  box : ‖p‖ ≤ 1
  test : ‖q‖ ≤ 1
  pose : ‖p - q‖ ≤ P (-V)

namespace Probe
variable {V : ℝ} {j s : ℕ} (h : x.Probe V j s y z p q)
include h

lemma place (i k) (le : j ≤ i) (ik : i ≤ k.natAbs) :
    ‖x.full y k - x.wide s z k‖ ≤ P (-V - 10 * x.N - d.σ * i) := by
  have index := h.endpoint i k ik
  rw [wide]
  split
  · rcases h.agree k (le.trans ik) with e | cheap
    · rw [full, full, e]
      exact same (P_pos _).le _
    · exact (h.shift y z k).trans (pm (by est [index, x.tiny k, cheap, h.deep]))
  · rename_i lt
    have lt : (1000 : ℝ) * s < x.low k := by exact_mod_cast lt_of_not_ge lt
    exact (h.error y k).trans (pm (by
      est [index, x.tiny k, h.deep, lt, x.low_bound k, h.pay]))

lemma mass : ‖d.m - x.mass s‖ ≤ P (-V - 10 * x.N - s) := by
  rw [norm_sub_rev]
  exact (x.mass_err s).trans (pm (by est [x.bits_ge s, h.lo, h.pay]))

lemma twin (a i) (le : j ≤ i) :
    let e : Edge := ⟨a, i⟩
    ‖(x.full y e.near, x.full y e.far) - (x.wide s z e.near, x.wide s z e.far)‖ ≤
      P (-V - 10 * x.N - d.σ * i) :=
  both (h.place _ _ le (by rw [Edge.natAbs_near])) (h.place _ _ le (by
    rw [Edge.natAbs_far]; exact Nat.le_succ _))

private lemma retained (a i u) (le : j ≤ i) (pay : d.σ * i ≤ s) :
    ‖x.exactInc y p a i u - d.M.increments x.song (x.mass s) (x.wide s z) q a i u‖ ≤
      P (-V - 5 * x.N - d.σ * i) := by
  have second := h.bounds.lip _ _ _ (h.adm_true y ⟨a, i⟩ h.test u) (h.adm s z _ h.test u)
  have external := both (both (h.mass.trans (pm (by est [pay]))) (h.twin a i le))
    (same (P_pos _).le (q, u))
  have internal := h.lip_eq y a i h.box h.test h.pose (same (P_pos _).le u)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (x.exactInc y q a i u) _).trans ?_
  refine (add_le_add internal
    (second.trans (mul_le_mul_of_nonneg_left external d.C_pos.le))).trans ?_
  rw [lip]
  power_bound pb [h.C, h.small_decay i]
  est [h.deep, x.slow_deep i, h.index i]

lemma defect (a i u) (le : j ≤ i) :
    ‖x.exactInc y p a i u - if i < d.H * s then
      d.M.increments x.song (x.mass s) (x.wide s z) q a i u else 0‖ ≤
      P (-V - 5 * x.N - d.σ * i) := by
  split
  · rename_i lt
    have lt : (i : ℝ) < d.H * s := by exact_mod_cast lt
    exact h.retained a i u le (by est [lt, d.one, d.σ_pos])
  · rename_i lt
    have lt : (d.H : ℝ) * s ≤ i := by exact_mod_cast le_of_not_gt lt
    have pay : s ≤ d.σ * i := by est [lt, d.one, d.σ_pos]
    rw [sub_zero]
    exact (h.decays y h.box a i u).trans (pm (by est [h.lo, h.pay, h.deep, pay]))

lemma compare (a i) (le : j ≤ i) :
    ‖d.M.states x.song d.m (x.full y) p a i - x.basic s z q a i‖ ≤ P (-V) := by
  refine ((h.green y h.box a).approx_error _ (E := P (-V - 4 * x.N))
    (h.fee_cost i) (h.fee_small i) ?_ d.H).trans ?_
  · exact fun _ => h.cost _ (fun _ lt => h.defect a _ _ (le.trans lt)) (by est)
  · rw [fee]
    power_bound pb
    est [x.monetize i, x.time_mono le, h.lo, h.early, h.deep]

end Probe

/-! ## Via the root of the center equations -/

def target (x : World d) (y : Trial) : Duo → Duo :=
  d.M.discrepancy x.song d.m (x.full y)

def root (x : World d) (y : Trial) : Duo := Tri.root (x.target y)

lemma Probe.center_err {V} (h : x.Probe V 0 x.n₀ y z p p) :
    ‖x.discrepancy z p - x.target y p‖ ≤ P (-V + 0.005 * x.τ 0) := by
  rw [norm_sub_rev]
  refine (h.bounds.center (d.m, p, _) _ ⟨same d.δ_pos.le d.m, h.box⟩
    (h.center x.n₀ h.box _)).trans ?_
  rw [x.read]
  refine (mul_le_mul_of_nonneg_left (c := P (-V)) ?_ (P_pos _).le).trans ?_
  · refine both (h.mass.trans (pm (by est [h.deep]))) (both (same (P_pos _).le _) ?_)
    exact (pi_norm_le_iff_of_nonneg (P_pos _).le).mpr fun a => h.compare a _ le_rfl
  · power_bound pb
    est

lemma pose_box (x : World d) (z) : ‖x.pose z‖ ≤ 1 :=
  Tri.approx_box _ _

namespace Ready
variable (h : x.Ready)
include h

lemma regular (y) : Tri.Regular (x.target y) (d.C₀ * d.ρ₀ ^ x.song.c) d.C₀ :=
  h.bounds.regular _ (h.full y)

-- Save the iteration estimate.
lemma tri_bound :
    |Tri.cost d.C₀ * (d.C₀ * d.ρ₀ ^ x.song.c)| ≤ P (-50 * x.N) := by
  power_bound pb [h.tri, h.C₀, h.center_decay]
  est [h.deep]

lemma tri_small :
    Tri.cost d.C₀ * (d.C₀ * d.ρ₀ ^ x.song.c) ≤ 1 / 2 := by
  power_bound pb [h.tri_bound]
  · exact zero_lt_two
  · est [h.deep]

lemma pose_error {X} (lo : 0.9 * x.τ 0 ≤ X) (hi : X ≤ 3 * x.n₀)
    (agree : ∀ k, x.τ k < X → y k = z k) :
    ‖x.pose z - x.root y‖ ≤ P (-1.08 * X) := by
  have probe p (hp : ‖p‖ ≤ 1) : x.Probe (1.09 * X) 0 x.n₀ y z p p :=
    { toReady := h
      lo := by est [x.tiny 0, lo, h.deep]
      pay := by est [hi]
      early := by rw [time_zero]; est [hi]
      agree k _ := (lt_or_ge (x.τ k) X).imp (agree k) (fun le => by est [le])
      box := hp
      test := hp
      pose := same (P_pos _).le p }
  refine ((h.regular y).approx_error h.tri_small (fun p hp => (probe p hp).center_err) d.H).trans ?_
  have money : x.N * d.H = x.n₀ := x.monetize 0
  power_bound pb [h.tri_bound, h.tri]
  est [lo, hi, x.tiny 0, h.deep, money]

/-! ## Applying the estimates under the plan instructions -/

variable {far : Edge → Duo}

lemma frozen (plan : x.Follows p y far) :
    ‖p - x.root y‖ ≤ P (-1.07 * (3 * x.n₀)) := by
  obtain ⟨z, agree, round⟩ := plan.freeze
  have lo : 0.9 * x.τ 0 ≤ 3 * x.n₀ := by est +full [x.slow 0]
  have exactPose := h.pose_error lo le_rfl (fun k lt => agree k (h.stage_frozen k lt))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (x.pose z) _).trans ?_
  refine (add_le_add round exactPose).trans ?_
  power_bound pb
  rw [Nat.cast_mul, Nat.cast_ofNat]
  est [x.N_le, h.deep]

lemma center_ok (plan : x.Follows p y far) :
    ‖x.target y p‖ ≤ (x.song.L 0 ^ (2 : ℕ))⁻¹ := by
  have lip := (h.regular y).lip _ _ plan.box ((h.regular y).root_box h.tri_small)
  rw [(h.regular y).root_eq h.tri_small, sub_zero] at lip
  change ‖_‖ ≤ d.C₀ * ‖p - x.root y‖ at lip
  refine lip.trans ?_
  rw [Song.L]
  power_bound pb [h.C₀, h.frozen plan]
  · exact pow_pos (pow_pos zero_lt_two _) _
  · est +full [x.N_le, h.deep]

lemma far_ok (plan : x.Follows p y far) (e : Edge) :
    ‖d.M.states x.song d.m (x.full y) p e.side (e.i + 1) - far e‖ ≤
      P (-2 * x.song.n e.near) := by
  let V : ℝ := 3 * x.song.n e.near
  have lo := x.tiny e.near
  have hi := x.slow e.near
  have time := x.le_time e.natAbs_near.le
  have probe : x.Probe V e.i (x.high e) y y p p :=
    { toReady := h
      lo := by est +zeta [lo, hi, h.deep]
      pay := by rw [high]; est +zeta
      early := by est +zeta [time]
      agree _ _ := .inl rfl
      box := plan.box
      test := plan.box
      pose := same (P_pos _).le _ }
  refine (norm_sub_le_norm_sub_add_norm_sub _ (x.ask (x.high e) y p e) _).trans ?_
  rw [norm_sub_rev _ (far e)]
  refine (add_le_add (probe.compare _ _ (Nat.le_succ _)) (plan.far e)).trans ?_
  power_bound pb
  rw [Nat.cast_mul, Nat.cast_ofNat, high]
  est +zeta [lo, hi, h.deep]

lemma tracks (plan : x.Follows p y far) :
    d.M.Tracks x.song d.m (x.full y) p far where
  box := plan.box
  center := h.center_ok plan
  state e := (h.far_ok plan e).trans (by
    rw [Song.L]
    power_bound pb
    · exact pow_pos (pow_pos zero_lt_two _) _
    · est)

/-! ## Yaw verification -/

/-- Find the trial used at an encounter. Its pose was sufficiently accurate. -/
lemma trial (plan : x.Follows p y far) (i) :
    ∃ z q, x.Points i (y i) (x.yaw z q i) ∧
      ‖q‖ ≤ 1 ∧ ‖p - q‖ ≤ P (-(1.03 * x.τ i)) := by
  rcases lt_or_ge (x.stage i) d.stages with lt | ge
  · obtain ⟨z, agree, points⟩ := plan.early i lt
    refine ⟨z, _, points, x.pose_box z, ?_⟩
    have lo : 0.9 * x.τ 0 ≤ x.focus i := by rw [focus]; est [x.center_le i, x.τ_nonneg i]
    have hi := h.early_focus lt
    have exactPose := h.pose_error lo hi (fun k lk => agree k (h.stage_focus i k lk))
    refine (norm_sub_le_norm_sub_add_norm_sub _ (x.root y) _).trans ?_
    rw [norm_sub_rev _ (x.pose z)]
    power_bound pb [h.frozen plan, exactPose]
    est [hi, x.tiny i, h.deep, show x.focus i = 0.98 * x.τ i from rfl]
  · obtain ⟨z, hz⟩ := plan.tail i ge
    exact ⟨z, p, hz, plan.box, same (P_pos _).le p⟩

lemma longitude (plan : x.Follows p y far) {i : ℤ} (z) (hq : ‖q‖ ≤ 1)
    (pose : ‖p - q‖ ≤ P (-(1.03 * x.τ i)))
    (e : Edge) (le : e.i ≤ i.natAbs) (le' : i.natAbs ≤ e.i + 1) :
    let s := x.yawBudget i
    ‖d.M.longitude x.song e (arg e d.m (x.full y) p (far e)) -
     d.M.longitude x.song e (arg e (x.mass s) (x.wide s z) q (x.ask s z q e))‖ ≤
      P (-1.02 * x.τ i) := by
  intro s
  have lower k (ik : e.i ≤ k.natAbs) : 0.98 * x.τ i ≤ x.τ k :=
    h.close (le'.trans (Nat.succ_le_succ ik))
  have near := lower e.near e.natAbs_near.ge
  have cost : x.τ i ≤ x.song.n e.near := by est [near, x.slow e.near]
  have big := x.tiny i
  have probe : x.Probe (1.03 * x.τ i) e.i s y z p q :=
    { toReady := h
      lo := by est [big, h.deep]
      pay := by unfold s; est [x.τ_le_yaw i]
      early := by est [cost, x.le_time e.natAbs_near.le]
      agree k ik := .inr (by est [lower k ik, x.τ_nonneg i])
      box := plan.box
      test := hq
      pose := pose }
  have far_state : ‖far e - x.ask s z q e‖ ≤ P (-1.03 * x.τ i + 1) := by
    have prev := h.far_ok plan e
    rw [norm_sub_rev] at prev
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add prev (probe.compare _ _ (Nat.le_succ _))).trans ?_)
    power_bound pb
    est [cost]

  refine (h.bounds.long _ _ _ (h.adm_true y e plan.box _) (h.adm s z e hq _)).trans ?_
  rw [x.read]
  refine (mul_le_mul_of_nonneg_left (both (both ?_ ?_) (both ?_ far_state)) (P_pos _).le).trans ?_
  · exact probe.mass.trans (pm (by est [h.deep]))
  · exact (probe.twin e.side e.i le_rfl).trans (pm (by est [d.σ_pos, h.deep]))
  · exact pose.trans (pm (by est))
  · power_bound pb
    est [big, h.deep, x.τ_le (e.natAbs_near.le.trans le)]

omit h in
private lemma delta {L L' : Side → Side → ℝ} {b}
    (near : ∀ a, ‖L a - L' a‖ ≤ b) :
    |(L .future .future - L .past .past) - (L' .future .future - L' .past .past)| ≤ b + b := by
  have k a : |L a a - L' a a| ≤ b := (norm_le_pi_norm _ a).trans (near a)
  est [k .future, k .past]

lemma yaw_error (plan : x.Follows p y far) {i : ℤ} (z) (hq : ‖q‖ ≤ 1)
    (pose : ‖p - q‖ ≤ P (-(1.03 * x.τ i))) :
    |d.M.yaw x.song d.m (x.full y) p far i - x.yaw z q i| ≤ P (-x.τ i) := by
  let L (m W r') (f : Edge → Duo) (a : Side) :=
    let e := edgeAt i a
    d.M.longitude x.song e (arg e m W r' (f e))
  let s := x.yawBudget i
  refine (delta (L := L _ _ p far) (L' := L _ _ q (x.ask s z q))
    (fun a => h.longitude plan z hq pose _ (edgeAt_i_le i a) (le_edgeAt_i i a))).trans ?_
  power_bound pb
  est [x.tiny i, h.deep]

lemma points (plan : x.Follows p y far) (i : ℤ) :
    ∃ j : ℤ, |d.M.yaw x.song d.m (x.full y) p far i -
      2 * Real.pi * ((x.setting i (y i)).turns d.k (x.song.n i) + j)| ≤
      20 * x.song.L i ^ (-d.k.A) := by
  obtain ⟨z, q, ⟨j, round⟩, hq, pose⟩ := h.trial plan i
  refine ⟨j, (abs_sub_le _ _ _).trans ((add_le_add (h.yaw_error plan z hq pose) round).trans ?_)⟩
  rw [← neg_one_mul d.k.A, x.L, neg_one_mul, div_eq_mul_inv]
  have le : ((2 : ℝ) ^ x.low i)⁻¹ ≤ P (-x.τ i) := by power_bound pb; est [x.pay_low i]
  est [le, P_pos (-x.τ i)]

end Ready
end World
end OAI.MathematicalPhysics.NewtonianGravity.One.Predict
