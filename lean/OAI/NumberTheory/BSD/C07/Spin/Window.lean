module

public import OAI.NumberTheory.BSD.UltrafilterSum
public import Mathlib.Data.Int.Interval

/-!
# Følner windows and scale parameters for a marker change

Outer index `k` controls the window in additive rationals, inner index
`n` controls the geometry parameters. Conclusions:

* `Window.eventually_ready`: applicable at a fixed width (thus at
  any finitely many widths).
* `Window.tendsto_source`, `Window.tendsto_target`: limits of the
  dimension formulas on each side of the comparison maps.
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.Spin

open Transcendence.Schanuel.CAT
open Filter
open scoped Topology
noncomputable section

/-- Finite-stage index, with ultrafilter `Window.U`. -/
structure Window where
  k : ℕ
  n : ℕ

namespace Window

def U : Ultrafilter Window :=
  (uSum (hyperfilter ℕ) (fun _ => hyperfilter ℕ)).map fun ⟨k, n⟩ => ⟨k, n⟩


private theorem eventual {p : Window → Prop}
    (h : ∀ᶠ k in atTop, ∀ᶠ n in atTop, p ⟨k, n⟩) :
    ∀ᶠ w in (U : Filter _), p w :=
  Nat.hyperfilter_le_atTop (h.mono fun _ hi => Nat.hyperfilter_le_atTop hi)

instance : UL.Free U where
  exists_tendsto := ⟨k, fun _ h =>
    eventual <| (eventually_mem_set.mpr h).mono fun _ hi => Eventually.of_forall fun _ => hi⟩

private theorem tendsto {f : Window → ℝ} {g : ℕ → ℝ} {x : ℝ}
    (h : ∀ k, Tendsto (fun n => f ⟨k, n⟩) atTop (𝓝 (g k)))
    (hg : Tendsto g atTop (𝓝 x)) :
    Tendsto f U (𝓝 x) :=
  tendsto_map'_iff.mpr (tendsto_uSum
    (Eventually.of_forall fun k => (h k).mono_left Nat.hyperfilter_le_atTop)
    (hg.mono_left Nat.hyperfilter_le_atTop))

variable (w : Window)

/-- Mesh points on `[-b,b)` with denominator dividing `k!`. -/
def box (k b : ℕ) : Finset ℚ :=
  let a : ℤ := b * k.factorial
  (Finset.Ico (-a) a).image (fun (i : ℤ) => i / (k.factorial : ℚ))

def small (k : ℕ) : Finset ℚ := box k (k * (k+1))
def big (k : ℕ) : Finset ℚ := box k ((k+1) * (k+1))
def I : Finset ℚ := small w.k
def J : Finset ℚ := big w.k

private theorem card_box (k b : ℕ) : (box k b).card = 2 * b * k.factorial := by
  have hf : 0 < (k.factorial : ℚ) := by exact_mod_cast k.factorial_pos
  unfold box
  rw [Finset.card_image_of_injective]
  · zify
    rw [Int.card_Ico_of_le]
    · ring
    · have : 0 ≤ (b : ℤ) * k.factorial := by positivity
      omega
  · intro i j h
    exact_mod_cast (div_left_inj' hf.ne').mp h

private theorem card_big_pos (k : ℕ) : 0 < (big k).card := by
  have := k.factorial_pos
  rw [big, card_box]
  positivity

private theorem translate (d : ℚ) :
    ∀ᶠ k in atTop, ∀ t ∈ small k, t - d ∈ big k := by
  filter_upwards [eventually_ge_atTop d.den,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |d|)] with k hk hd
  have hf : 0 < (k.factorial : ℚ) := by exact_mod_cast k.factorial_pos
  obtain ⟨m, hm⟩ := Nat.dvd_factorial d.den_pos hk
  let j : ℤ := d.num * m
  have hj : (j : ℚ) = d * k.factorial := by
    simp [j, hm, ← mul_assoc, Rat.mul_den_eq_num]
  have hj' : |j| ≤ (k : ℤ) * k.factorial := by
    have : |(j : ℚ)| ≤ (k : ℚ) * k.factorial := by
      rw [hj, abs_mul, abs_of_pos hf]
      gcongr
    exact_mod_cast this
  simp only [small, big, box, Finset.mem_image, Finset.mem_Ico]
  rintro _ ⟨i, ⟨hl, hu⟩, rfl⟩
  refine ⟨i - j, ?_, ?_⟩
  · obtain ⟨a, b⟩ := abs_le.mp hj'
    have hf' : 0 ≤ (k.factorial : ℤ) := by positivity
    push_cast at hl hu ⊢
    constructor <;> linarith only [a, b, hl, hu, hf']
  · rw [Int.cast_sub, hj, sub_div, mul_div_cancel_right₀ _ hf.ne']

def N : ℚ := (w.n + 1)^2
def δ : ℚ := (w.n + 1)⁻¹
def m : ℕ := (w.n + 1)^4
def r : ℝ := 1 / (w.N * (w.J.card : ℝ))

def τ (t : ℚ) : ℚ := w.N + t
def p (t : ℚ) : ℚ := w.N / w.τ t
def ε (t : ℚ) : ℚ := w.δ - t^2 / w.τ t
def c (t u : ℚ) : ℚ := w.ε t * u / (w.ε t + u * w.p t ^ 2)
def step (t : ℚ) : ℚ := w.τ t / (w.m + 1)
def cost (t : ℚ) : ℚ := w.c t (w.step t)

theorem N_pos : 0 < w.N := by unfold N; positivity

theorem r_pos : 0 < w.r := by
  have hn : 0 < (w.N : ℝ) := by exact_mod_cast w.N_pos
  have hj : 0 < w.J.card := card_big_pos _
  unfold r
  positivity

theorem normalized : (w.J.card : ℝ) * (w.r * w.N) = 1 := by
  have hn : 0 < (w.N : ℝ) := by exact_mod_cast w.N_pos
  have hj : 0 < w.J.card := card_big_pos _
  unfold r
  field_simp

/-- Conditions at offset `t` for the comparison geometry. -/
structure Clear (t : ℚ) : Prop where
  τ_pos : 0 < w.τ t
  ε_pos : 0 < w.ε t

structure Ready (d : ℚ) : Prop where
  send {t} : t ∈ w.I → t - d ∈ w.J
  target {h} : h ∈ w.J → w.Clear (d + h)

variable {w} {d t : ℚ}

theorem Ready.source (hw : w.Ready d) (ht : t ∈ w.I) : w.Clear t := by
  simpa using hw.target (hw.send ht)

theorem Clear.step_pos (hw : w.Clear t) : 0 < w.step t :=
  div_pos hw.τ_pos (by positivity)

theorem Clear.c_pos (hw : w.Clear t) {u : ℚ} (hu : 0 < u) : 0 < w.c t u := by
  have := hw.ε_pos
  unfold c
  positivity

theorem Clear.cost_pos (hw : w.Clear t) : 0 < w.cost t := hw.c_pos hw.step_pos

private def inner (k : ℕ) : Filter Window := atTop.map (mk k)

private theorem δ_pos (w : Window) : 0 < w.δ := by unfold δ; positivity

variable (k : ℕ) (t : ℚ)

private theorem tendsto_δ : Tendsto δ (inner k) (𝓝 0) := by
  unfold inner
  rw [tendsto_map'_iff]
  simp only [Function.comp_def, δ]
  exact (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).inv_tendsto_atTop

private theorem tendsto_τ :
    Tendsto (fun w => w.τ t / w.N) (inner k) (𝓝 1) := by
  have h := tendsto_const_nhds (x := 1) |>.add (((tendsto_δ k).pow 2).const_mul t)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at h
  refine h.congr fun w => ?_
  simp only [δ, τ, N]
  field_simp

private theorem tendsto_p :
    Tendsto (fun w => w.p t) (inner k) (𝓝 1) := by
  simpa only [inv_one, inv_div, p] using (tendsto_τ k t).inv₀ one_ne_zero

private theorem eventually_τ :
    ∀ᶠ w in inner k, 0 < w.τ t := by
  filter_upwards [(tendsto_τ k t).eventually_const_lt zero_lt_one] with w hw
  exact (div_pos_iff_of_pos_right w.N_pos).mp hw

private theorem tendsto_ε :
    Tendsto (fun w => w.ε t / w.δ) (inner k) (𝓝 1) := by
  have h := tendsto_const_nhds (x := 1) |>.sub
    (((tendsto_p k t).const_mul (t^2)).mul (tendsto_δ k))
  rw [mul_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_τ k t] with w hw
  simp only [ε, p, N, δ]
  field_simp

private theorem eventually_clear :
    ∀ᶠ w in inner k, w.Clear t := by
  filter_upwards [eventually_τ k t,
    (tendsto_ε k t).eventually_const_lt zero_lt_one] with w h h'
  exact ⟨h, (div_pos_iff_of_pos_right w.δ_pos).mp h'⟩

theorem eventually_ready (d : ℚ) : ∀ᶠ w in (U : Filter Window), w.Ready d := by
  apply eventual
  filter_upwards [translate d] with k hk
  have : ∀ᶠ n in atTop, ∀ h ∈ big k, (mk k n).Clear (d+h) :=
    (Finset.eventually_all _).mpr fun h _ => eventually_clear k (d+h)
  exact this.mono fun n hn => ⟨hk _, hn _⟩

private theorem tendsto_m :
    Tendsto (fun w => (w.m : ℚ)/(w.m + 1)) (inner k) (𝓝 1) := by
  have h := (tendsto_δ k).pow 4 |>.const_add 1
  rw [zero_pow (by decide), add_zero] at h
  have h := h.inv₀ one_ne_zero
  rw [inv_one] at h
  refine h.congr fun w => ?_
  simp only [δ, m]
  push_cast
  field_simp

private theorem tendsto_step :
    Tendsto (fun w => w.step t / w.ε t) (inner k) (𝓝 0) := by
  have h := (((tendsto_τ k t).mul (tendsto_m k)).div (tendsto_ε k t) one_ne_zero).mul
    (tendsto_δ k)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_clear k t] with w hw
  have := hw.ε_pos
  simp only [δ, m, N, step, Pi.div_apply]
  push_cast
  field_simp

private theorem tendsto_cost :
    Tendsto (fun w => (w.m : ℚ) * w.cost t / w.N) (inner k) (𝓝 1) := by
  have h := ((tendsto_step k t).mul ((tendsto_p k t).pow 2)).const_add 1
  rw [zero_mul, add_zero] at h
  have h := ((tendsto_m k).mul (tendsto_τ k t)).div h one_ne_zero
  rw [mul_one, div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_clear k t] with w hw
  have := hw.ε_pos
  have := hw.τ_pos
  have := w.N_pos
  simp only [cost, c, step, Pi.div_apply]
  field_simp

private theorem tendsto_ratio :
    Tendsto (fun k => ((small k).card : ℝ) * (1 / (big k).card)) atTop (𝓝 1) := by
  have h := tendsto_const_nhds (x := (1 : ℝ)) |>.sub tendsto_one_div_add_atTop_nhds_zero_nat
  rw [sub_zero] at h
  refine h.congr fun k => ?_
  have := k.factorial_pos
  simp only [small, big, card_box]
  push_cast
  field_simp
  ring

theorem tendsto_source :
    Tendsto (fun w : Window => ∑ t : w.I, w.m * (w.r * w.cost t)) U (𝓝 1) := by
  refine tendsto (fun k => ?_) tendsto_ratio
  rw [show (((small k).card : ℝ) * (1 / (big k).card)) =
    ∑ _ : small k, 1 / ((big k).card : ℝ) by simp]
  change Tendsto (fun n => ∑ t : small k, (mk k n).m * ((mk k n).r * (mk k n).cost t))
    atTop _
  refine tendsto_finsetSum _ fun t _ => ?_
  have h := (Rat.continuous_coe_real.continuousAt.tendsto.comp (tendsto_cost k t)).div_const
    ((big k).card : ℝ)
  rw [Rat.cast_one, inner, tendsto_map'_iff] at h
  refine h.congr fun n => ?_
  simp only [Function.comp_apply, r, J]
  push_cast
  ring

theorem tendsto_target (d : ℚ) (x b : ℝ) :
    Tendsto (fun w : Window => ∑ h : w.J, w.r * w.τ (d+h) * (x + w.ε (d+h) * b)) U (𝓝 x) := by
  refine tendsto (fun k => ?_) tendsto_const_nhds
  change Tendsto (fun n => ∑ h : big k,
      (mk k n).r * (mk k n).τ (d+h) * (x + (mk k n).ε (d+h) * b)) atTop (𝓝 x)
  have hs : ∑ _ : big k, (1 / ((big k).card : ℝ)) * x = x := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    have := card_big_pos k
    field_simp
  rw [← show 𝓝 _ = 𝓝 x from congrArg _ hs]
  refine tendsto_finsetSum _ fun h _ => ?_
  have he := (tendsto_ε k (d+h)).mul (tendsto_δ k)
  simp only [mul_zero, div_mul_cancel₀ _ (δ_pos _).ne'] at he
  have ht := Rat.continuous_coe_real.continuousAt.tendsto.comp (tendsto_τ k (d+h))
  have he := Rat.continuous_coe_real.continuousAt.tendsto.comp he
  have hl := (ht.div_const ((big k).card : ℝ)).mul ((he.mul_const b).const_add x)
  rw [Rat.cast_one, Rat.cast_zero, zero_mul, add_zero, inner, tendsto_map'_iff] at hl
  refine hl.congr fun n => ?_
  simp only [Function.comp_apply, r, J]
  push_cast
  ring

end Window

end
end OAI.NumberTheory.BSD.Spin
