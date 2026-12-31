module

public import OAI.NumberTheory.Langlands.Depths.Window
public import OAI.NumberTheory.Langlands.Length.Profile
import Mathlib.Tactic.Linarith

/-!
# Slicing estimates

Devissage for subadditive weights by estimates on short nearly flat layers.
Use on a fee minus a multiple of length. The defect in the hypothesis
is `initial slope * width - length`. Total defect for a slicing
is bounded telescopically.
-/

public section

namespace OAI.NumberTheory.Langlands.Depths.Win

variable {C : Ac} [Abel C] [Measured C] [Depths C] [(len C).DepthBounded] {w : ℝ}

@[expose]
def Subadd (p : Win C w → ℝ) : Prop :=
  ∀ ⦃X Y Z⦄ ⦃f : Mor X Y⦄ ⦃g : Mor Y Z⦄, ShortExactA f g → p Y ≤ p X + p Z


variable {p : Win C w → ℝ}

theorem Subadd.slice_bound (h : Subadd p)
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 < d)
    (test : ∀ X, Killed d (incl X) →
      p X ≤ c * ((len C).profile (incl X) 0 * d - len _ X))
    (X : Win C w) :
    p X ≤ c * ((len C).profile (incl X) 0 * d) := by
  suffices hh : ∀ (n : ℕ) (X), Killed (n * d) (incl X) →
      p X ≤ c * ((len C).profile (incl X) 0 * d) by
    obtain ⟨n, hn⟩ := exists_nat_gt (w / d)
    exact hh n X ((killed X).mono ((div_lt_iff₀ hd).mp hn).le)
  intro n
  induction n with
  | zero =>
    intro X hk
    rw [Nat.cast_zero, zero_mul] at hk
    exact (test X (hk.mono hd.le)).trans
      (mul_le_mul_of_nonneg_left (sub_le_self _ ((len _).nonneg _)) hc)
  | succ n ih =>
    intro X hk
    rw [Nat.cast_succ, add_mul, one_mul] at hk
    let s := D d (incl X)
    let Y : Win C w := ⟨s.obj, (killed X).sub s⟩
    let Z : Win C w := ⟨s.quot, (killed X).quot s⟩
    have short : ShortExactA (liftMap s.incl : Mor Y X) (liftMap s.proj : Mor X Z) :=
      ⟨s.short.monic, s.short.exact, s.short.epic⟩
    have hY := ih Y ((killed_add_D (mul_nonneg (Nat.cast_nonneg n) hd.le) hd.le).mp hk)
    refine (h short).trans ((add_le_add hY (test Z (killed_T ..))).trans ?_)

    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ hc
    have h1 : (len C).profile (incl Y) 0 * d ≤ len _ Z := by
      change (len C).profile (D d (incl X)).obj 0 * d ≤ _
      rw [(len _).profile_D _ hd.le le_rfl, add_zero]
      exact (len _).profile_mul_le_h _ hd.le
    have h2 : (len C).profile (incl Z) 0 * d ≤ (len C).profile (incl X) 0 * d :=
      mul_le_mul_of_nonneg_right ((len _).profile_quot s 0) hd.le
    linarith


omit [(len C).DepthBounded] in
theorem Subadd.sub_len (h : Subadd p) (a : ℝ) :
    Subadd (fun X ↦ p X - a * len _ X) := by
  intro X Y Z f g s
  dsimp only
  rw [(len _).add s, mul_add]
  linarith [h s]

theorem Subadd.slice (h : Subadd p)
    {a c : ℝ} (hc : 0 ≤ c)
    (test : ∀ δ : ℝ, 0 < δ → ∃ d, 0 < d ∧ d ≤ δ ∧
      ∀ X, Killed d (incl X) →
      p X - a * len _ X ≤ c * ((len C).profile (incl X) 0 * d - len _ X))
    (X : Win C w) :
    p X ≤ a * len _ X := by
  let q := fun Y ↦ p Y - a * len _ Y
  have hq : Subadd q := h.sub_len a
  by_contra! hn
  have hpos : 0 < q X := sub_pos.mpr hn
  let r := (len C).profile (incl X) 0
  have hr : 0 ≤ r := (len _).profile_nonneg _ _
  have hcr : 0 < c * r + 1 := add_pos_of_nonneg_of_pos (mul_nonneg hc hr) zero_lt_one
  obtain ⟨d, hd, hδ, t⟩ := test _ (div_pos hpos hcr)
  have h1 : q X ≤ c * (r * d) := hq.slice_bound hc hd t X
  linarith [(le_div_iff₀ hcr).mp hδ]

end OAI.NumberTheory.Langlands.Depths.Win
