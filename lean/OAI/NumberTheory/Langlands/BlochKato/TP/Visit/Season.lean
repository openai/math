module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Exhibit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Bundle
public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Meter

@[expose] public section

set_option autoImplicit false

noncomputable section

/-! ## Season: Structure assumptions for volume argument -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit

variable {E : Point}

def Reel.Live (R : Reel E) : Prop := ∀ v, 0 < span v → (R.T v).Body

abbrev Probe := Fin 2 × {k : ℕ // 0 < k}

def Probe.title (i : Probe) : Title := (i.1, .inr i.2)

namespace Flight
variable (F : Flight E)

def cold (i : Probe) (r : ℝ) : Set F.S.Base :=
  F.y i.1 i.2 0 ⁻¹' ((F.Y i.1 i.2).T 0).B r

/-- Temperature cooling by finitely many joint readings. -/
def Chill : Prop :=
  ∀ (D : ℕ) (ε : ℝ), 0 < ε → ∃ (s : Finset Probe) (δ : ℝ), 0 < δ ∧ ∀ n,
    Fare E ((F.S.T 0).B (jump n ^ D) ∩ {x | ∀ i ∈ s, x ∈ F.cold i (δ / jump n)})
      ((F.S.T 0).B (jump n)⁻¹) (ε * n)

end Flight

namespace Exhibit
variable {F : Flight E} (G : Exhibit F)

structure Season : Prop extends G.Opening where
  xlive : F.X.Live
  live i : (G.showAt i).Live
  core : (F.S.T 0).Meter
  chill : F.Chill

def fees := ∑' i, G.m i / G.t i

def rad (r : ℝ) (p : ℕ) (i : Title) := r * G.w i / G.t i ^ p

namespace Season
variable {G} (a : G.Season)
include a

theorem two (i) : 0 < G.t i := lt_of_lt_of_le (by norm_num) (a.tax i)

theorem rad_pos {r} (h : 0 < r) (p i) : 0 < G.rad r p i :=
  div_pos (mul_pos h (a.weight i)) (pow_pos (a.two i) _)

theorem rad_up (r w : ℝ) (p i) :
    (w * G.t i) ^ G.K * G.rad r (p + G.K) i =
      G.rad (w^G.K * r) p i := by
  rw [rad, rad, mul_pow, pow_add]
  have := a.two i
  field_simp

theorem tight {v r} (h : 0 < span v) (l : 0 < r) (p) : Tight E (G.Portrait v r p) := by
  have k := (Tight.countable (fun i =>
    ((a.live i _ h).tight (a.rad_pos l p i)).pre
      (E.equivar_linearMap (G.post i v)))).1
  simpa only [Portrait, Set.ofPred_forall, Set.ofPred_mem_eq, Set.preimage, rad] using k

theorem fees_nn : 0 ≤ G.fees :=
  tsum_nonneg fun i => div_nonneg (a.mass i) (a.two i).le

theorem read {v} (h : 0 < span v) {r} (l : 0 < r) {p s}
    (hs : s ∈ G.Portrait v r p) (z k) (hk : 0 < k) :
    F.y z k v s ∈ ((F.Y z k).T v).B (r * gust k) := by
  let i : Title := (z, .inr ⟨k, hk⟩)
  exact (a.live i _ h).mono (a.rad_pos l p i)
    (div_le_self (mul_pos l (a.weight i)).le (one_le_pow₀ (by linarith [a.tax i]))) (hs i)

end Season
end Exhibit

namespace Reel.Live
variable {R : Reel E} {K : ℕ} {m : ℝ}

theorem cut (a : R.Live) (h : R.Price K m) (m0 : 0 ≤ m)
    {v u p} (c : Clip v u p) {r H : ℝ} (l : 0 < r) (q : 2 ≤ H) :
    Fare E ((R.T v).B r) ((R.cut v u p) ⁻¹' (R.T u).B (H ^ K * r)) (m * span u / H) := by
  have : 0 < H := by linarith
  exact .mk (div_nonneg (mul_nonneg m0 c.pos.le) this.le)
    (((a _ c.pos).tight (by positivity)).pre (E.equivar_linearMap _))
    (h.cut c _ _ l q)

end OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Reel.Live

/-! ## Altitude: Stage accounting -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit

open Filter Tower Reel

def size (n : ℕ) : ℕ := (2 ^ n)^4
def slipstream (n : ℕ) : ℝ := (jump n ^ 2)⁻¹

theorem size_eq (n) : (size n : ℝ) = jump n ^ 4 := by simp [size, jump]

theorem size_pos (n) : 1 ≤ size n := by unfold size; exact one_le_pow₀ (one_le_pow₀ (by decide))

theorem wpos (n) : (1 : ℝ) ≤ size n := by exact_mod_cast size_pos n

theorem wide_ge (n) : 1 ≤ span (wide (size n)) := by rw [span_wide]; exact wpos n

theorem size_lim : ∀ᶠ n in atTop, 2 ≤ size n := by
  filter_upwards [eventually_gt_atTop 0] with n hn
  change (1 : ℕ) < (2 ^ n)^4
  exact one_lt_pow₀ (one_lt_pow₀ (by decide) hn.ne') (by decide)

theorem slip_pos (n) : 0 < slipstream n := inv_pos.mpr (pow_pos (jump_pos _) _)
theorem slip_le (n) : slipstream n ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (jump_ge _))

theorem slip_eq (n) : slipstream n = (Real.sqrt (size n))⁻¹ := by
  rw [size_eq, show (4:ℕ) = 2 * 2 from rfl, pow_mul, Real.sqrt_sq (sq_nonneg _)]
  rfl

/-- Eventually the slipstream radius, even enlarged by a fixed factor,
falls well below the cooling target scale. -/
theorem slip_lim (C : ℝ) {δ : ℝ} (l : 0 < δ) :
    ∀ᶠ n in atTop, C * slipstream n ≤ δ / jump n := by
  filter_upwards [jump_lim.eventually (eventually_ge_atTop (C/δ))] with n hn
  have := jump_pos n
  unfold slipstream
  field_simp
  exact (div_le_iff₀ l).mp hn

theorem slip_log (D n : ℕ) :
    Real.log (jump n ^ D / slipstream n) ≤ (D + 2 : ℝ) * n := by
  rw [slipstream, div_inv_eq_mul, ← pow_add, jump, Real.log_pow, Real.log_pow]
  have : Real.log 2 ≤ 1 :=
    (Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)).trans (by norm_num)
  push_cast
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) this) (by positivity)

namespace Flight

variable {E : Point} (F : Flight E) {n : ℕ}

def Peak (D : ℕ) (s : Finset Probe) (j : Fin (size n)) : Set (F.S.T (rest j)).X :=
  (F.S.toe F.q j ⁻¹' (F.S.T 0).B (jump n ^ D)) ∩
    {x | ∀ i ∈ s, x ∈ F.Lite i.1 i.2 (rest j) (jump n ^ D)}

end OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Flight
