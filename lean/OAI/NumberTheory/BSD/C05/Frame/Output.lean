module
public import OAI.NumberTheory.BSD.C05.Frame.Bench
public import OAI.NumberTheory.BSD.C05.Frame.Param

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace OAI.NumberTheory.BSD.GFrame
open Filter Topology
open scoped RealInnerProductSpace Studio.Fast

variable {m : ℕ} {B : ℕ → Bench}
variable (s : ∀ n, (B n).State) (F : ∀ n, Frame (B n).ι m)

local notation "Param" => Pair (Fin m)
local notation:max "z_" n:arg => run (F n)
local notation:max "Q_" n:arg b:arg x:arg => Bench.test (B n) b (z_ n x)
local notation:max "g_" n:arg b:arg x:arg => Studio.State.g (s n) (Q_ n b x)
local notation:max "c_" n:arg x:arg => Bench.c (B n) (z_ n x)

/-- Estimates on a sequence of deterministic frames.
The last `centered` estimate is redundant but useful. -/
structure Output (α C : ℝ) : Prop where
  bound (R : ℝ) : ∃ M, ∀ᶠ n in atTop, ∀ x : Param, ‖x‖ ≤ R →
    wnorm (B n).w (c_ n x) ≤ M
  rClose (R ε : ℝ) : 0 < ε → ∀ᶠ n in atTop, ∀ b x, ‖x‖ ≤ R →
    wnorm (B n).w ((B n).errR b (z_ n x)) ≤ ε
  eClose (R ε : ℝ) : 0 < ε → ∀ᶠ n in atTop, ∀ b b' x y, ‖x‖ ≤ R → ‖y‖ ≤ R →
    |(B n).errE b b' (z_ n x) (z_ n y)| ≤ ε
  moments (j : ℕ) : 2 ≤ j → ∀ᶠ n in atTop, ∀ i k,
    ∑ l, (B n).w l * |(B n).c ((F n i).1,(F n k).2) l| ^ j ≤ (C*j)^j
  pairing (R ε : ℝ) : 0 < ε → ∀ᶠ n in atTop, ∀ b b' x y,
    Allowed b x → Allowed b' y → ‖x‖ ≤ R → ‖y‖ ≤ R →
      |⟪g_ n b x, g_ n b' y⟫ - wdot (B n).w (c_ n x) (c_ n y) - gram α x y| ≤ ε
  residual (R ε : ℝ) : 0 < ε → ∀ᶠ n in atTop, ∀ b x, Allowed b x → ‖x‖ ≤ R →
    (s n).res ((s n).G (Q_ n b x)) ≤ ε
  centered (R ε : ℝ) : 0 < ε → ∀ᶠ n in atTop, ∀ b x y,
    Allowed b x → Allowed b y → ‖x‖ ≤ R → ‖y‖ ≤ R →
      |(s n).b (Q_ n b x) (Q_ n b y) - ⟪g_ n b x, g_ n b y⟫| ≤ ε

class Extraction : Prop where
  extract (B : ℕ → Bench) (h : Inputs B) :
    ∃ α C, 0 < α ∧ 0 < C ∧
      ∀ (m : ℕ), 2 ≤ m → ∀ (D : ∀ n, Set (Frame (B n).ι m)), (∀ n, Dense (D n)) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          ∃ (s : ∀ n, (B (φ n)).State) (F : ∀ n, Frame (B (φ n)).ι m),
            (∀ n, F n ∈ D (φ n)) ∧ Output (B := fun n => B (φ n)) s F α C

namespace Output
variable {s F} {α C : ℝ} (h : Output (B := B) s F α C)
include h

lemma pair_tendsto {b b' : Bool} {x y : Param} (hx : Allowed b x) (hy : Allowed b' y) :
    Tendsto (fun n => ⟪g_ n b x, g_ n b' y⟫ - wdot (B n).w (c_ n x) (c_ n y))
      atTop (𝓝 (gram α x y)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h.pairing (max ‖x‖ ‖y‖) (ε/2) (half_pos hε)] with n hn
  exact (hn _ _ _ _ hx hy (le_max_left ..) (le_max_right ..)).trans_lt (half_lt_self hε)

lemma res_tendsto {b : Bool} {x : Param} (hx : Allowed b x) :
    Tendsto (fun n => (s n).res ((s n).G (Q_ n b x))) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h.residual ‖x‖ (ε/2) (half_pos hε)] with n hn
  rw [Real.dist_0_eq_abs, abs_of_nonneg (show 0 ≤ (s n).res _ from dist_nonneg)]
  exact (hn _ _ hx le_rfl).trans_lt (half_lt_self hε)

lemma centered_tendsto {b : Bool} {x y : Param} (hx : Allowed b x) (hy : Allowed b y) :
    Tendsto (fun n => (s n).b (Q_ n b x) (Q_ n b y) - ⟪g_ n b x, g_ n b y⟫)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h.centered (max ‖x‖ ‖y‖) (ε/2) (half_pos hε)] with n hn
  rw [Real.dist_0_eq_abs]
  exact (hn _ _ _ hx hy (le_max_left ..) (le_max_right ..)).trans_lt (half_lt_self hε)

lemma r_tendsto (b) (x : Param) :
    Tendsto (fun n => wnorm (B n).w ((B n).errR b (z_ n x))) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h.rClose ‖x‖ (ε/2) (half_pos hε)] with n hn
  rw [Real.dist_0_eq_abs, abs_of_nonneg (wnorm_nonneg ..)]
  exact (hn _ _ le_rfl).trans_lt (half_lt_self hε)

lemma e_tendsto (b b') (x y : Param) :
    Tendsto (fun n => (B n).errE b b' (z_ n x) (z_ n y)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h.eClose (max ‖x‖ ‖y‖) (ε/2) (half_pos hε)] with n hn
  rw [Real.dist_0_eq_abs]
  exact (hn _ _ _ _ (le_max_left ..) (le_max_right ..)).trans_lt (half_lt_self hε)

end Output
end OAI.NumberTheory.BSD.GFrame
