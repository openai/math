module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Graph.Scene
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TimeCell.TimeCell


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Graph

open P2 Real

open NumberField Arch Filter

variable {p : Plan} {c C : ℝ} {n : ℕ}

private lemma modulus (p : Plan) (hc : 0 < C) :
    ∀ᶠ n in atTop, ∀ m : ℕ, 0 < m → (m : ℝ) ≤ (C*p.X n)^2 →
      (m : p.W (p.M n)) ≠ 0 := by
  have hsl : 0 < p.slack := zero_lt_one.trans_le p.slack_ge
  have h : ∀ᶠ n in atTop, (p.slack * p.X n ^ (-p.K)) * (C*p.X n)^2 < 1 := by
    monomial_speed p.scale [p.K_ge]
  filter_upwards [h] with n hlt
  intro m hm hm' hzero
  have hd := p.wd_eq_zero.mp (show p.wd (p.M n) m = 0 by rw [map_natCast,hzero])
  obtain ⟨x,hx⟩ := (p.speed n).assoc.dvd.trans ((pow_dvd_pow _ (p.s_le_M n)).trans hd)
  have hx0 : x ≠ 0 := right_ne_zero_of_mul (by rw [← hx]; exact_mod_cast hm.ne')
  have he : embed x = (p.speed n).arch⁻¹ * embed (m : 𝓞 p.E) := by
    rw [hx,map_mul]
    ext j
    exact (inv_mul_cancel_left₀ ((p.speed n).arch_ne j) _).symm
  refine hlt.not_ge ((one_le_norm_embed hx0).trans ?_)
  rw [he,map_natCast]
  have hu : ‖(m : Arch p.E)‖ ≤ (m : ℝ) := by simp
  exact (norm_mul_le _ _).trans (mul_le_mul (p.speed_inv n)
    (hu.trans hm') (norm_nonneg _) ((norm_nonneg _).trans (p.speed_inv n)))

private def NoArch (p : Plan) (n : ℕ) (c C : ℝ) :=
  ∀ pal : Palette p n c, ∀ q, q ∉ pal.bad → size q ≤ C*p.X n → ∀ g : pal.F.G,
    IsConj (pal.F.res (ratPlace q).arithFrob) g → g^2 ≠ 1

private lemma noArch (p : Plan) (hc : 0 < C) : ∀ᶠ n in atTop, NoArch p n c C := by
  filter_upwards [modulus p hc] with n hm
  intro pal q hq hq' g he hg
  have hp : 1 < q.val^2 := one_lt_pow₀ q.prop.one_lt (by decide)
  refine hm (q.val^2-1) (Nat.sub_pos_of_lt hp) ?_ ?_
  · rw [Nat.cast_sub hp.le,Nat.cast_pow,Nat.cast_one]
    exact (sub_le_self _ zero_le_one).trans (pow_le_pow_left₀ (size_pos q).le hq' _)
  rw [Nat.cast_sub hp.le,Nat.cast_pow,Nat.cast_one, ← chi_eq pal hq he,
    ← Units.val_pow_eq_pow_val, ← map_pow, hg, map_one, Units.val_one, sub_self]

/-- Logarithmic budget to control the cell energy and log of the
largest prime in the graphs. -/
private structure Allowance (p : Plan) (n : ℕ) (c C W : ℝ) : Prop where
  log_le : Real.log (C*p.X n) ≤ W
  energy : ∀ pal : Palette p n c, ∀ y : TimeCell,
    y.F = pal.F → y.dur ∈ Set.Icc (1/(p.X n)^C) (1/(p.X n)^6) →
    y.openProfile.energy ≤ W * exp y.b * y.mass

private lemma allowance (p : Plan) (hc : 8 ≤ C) :
    ∃ k, 1 ≤ k ∧ ∀ n, Allowance p n c C (k*p.B n) := by
  obtain ⟨K,hK,h⟩ := TimeCell.energy_cutProfile_le
  obtain ⟨k,hk,hk₁,hk₂⟩ : ∃ k, 1 ≤ k ∧ log C + log p.q ≤ k ∧
      K * (c + log 3 + C * log p.q) ≤ k := by
    simp only [← max_le_iff]
    exact ⟨_,le_rfl⟩
  refine ⟨k,hk,fun n => ?_⟩
  have hc0 : 0 < C := by linarith only [hc]
  constructor
  · rw [log_mul hc0.ne' (p.X_pos n).ne']
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hk₁ (p.B_pos n).le)
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (log_nonneg (by linarith only [hc]))
      (p.one_le_B n)) (p.log_le n)
  · intro pal y hy hd
    have hx := p.X_pos n
    have hy1 : y.dur ≤ 1 :=
      hd.2.trans (div_le_self zero_le_one (one_le_pow₀ (p.one_le_X n)))
    have hy2 : 1 / y.dur ≤ p.X n ^ C := by
      rw [div_le_iff₀' y.dur_pos]
      exact (div_le_iff₀ (by positivity)).mp hd.1
    refine (h y hy1 .open).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le) y.mass_pos.le)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hk₂ (p.B_pos n).le)
    rw [mul_assoc K]
    refine mul_le_mul_of_nonneg_left ?_ hK.le
    change y.F.logRootDisc + _ ≤ _
    rw [hy,add_assoc c,add_mul]
    refine add_le_add pal.disc ?_
    calc
      _ ≤ log (3 * p.X n ^ C) :=
        log_le_log (by have := y.dur_pos; positivity)
          (by linarith only [hy2,one_le_rpow (p.one_le_X n) hc0.le])
      _ ≤ _ := by
        rw [log_mul (by norm_num) (by positivity),log_rpow hx,add_mul,mul_assoc C]
        exact add_le_add (le_mul_of_one_le_right (log_nonneg (by norm_num)) (p.one_le_B n))
          (mul_le_mul_of_nonneg_left (p.log_le n) hc0.le)

private lemma setup {I J Y Z : Type} [Fintype Y] [Fintype Z] {L W H δ : ℝ}
    (h : Allowance p n c C W) (ha : NoArch p n c C)
    (b : Budget (p.R n) L (p.X n) C W H δ) (hbad : c*p.B n ≤ √L)
    (pal : Palette p n c) {S : Sides pal.F I Y} {T : Sides pal.F J Z}
    (g : Geom S T (p.R n) L (p.X n) C) :
    Scene S T pal.bad (p.R n) L (p.X n) C W H δ where
  g := g
  b := b
  energy := h.energy pal
  card := pal.bad_card.trans hbad
  unram := pal.unram
  noArch q hq hq' := ha pal q hq
    (hq'.trans (mul_le_mul_of_nonneg_left b.upper b.c0.le))

private lemma count (p : Plan) (c : ℝ) :
    ∀ᶠ n in atTop, c*p.B n ≤ √(nearL p n) := by
  filter_upwards [p.B_tendsto.eventually (eventually_ge_atTop c)] with n hn
  calc
    _ ≤ p.B n ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hn (p.B_pos n).le
    _ ≤ _ := by
      apply le_sqrt_of_sq_le
      rw [← pow_mul]
      exact (pow_le_pow_right₀ (p.one_le_B n) (by decide : 2*2 ≤ 10)).trans
        (le_mul_of_one_le_left (pow_nonneg (p.B_pos n).le _) (p.R_ge n))

/-- With W a constant times the slow scale, all sufficiently large layouts
constitute scenes with the plan's near and far error targets. In particular,
`Scene.tighten` also gives scenes with target 100 W C⁴ R/H. -/
theorem scenes (p : Plan) (c : ℝ) (hc : 8 ≤ C) :
    ∃ k, 1 ≤ k ∧ ∀ᶠ n in atTop, ∀ pal : Palette p n c, ∀ P : Layout pal C,
      Scene P.s P.nside pal.bad (p.R n) (nearL p n) (p.X n) C (k*p.B n)
        (nearH p n) (p.nearErr n) ∧
      Scene P.s P.fside pal.bad (p.R n) (p.X n) (p.X n) C (k*p.B n)
        (farH p n) (p.farErr n) := by
  obtain ⟨k,hk,h⟩ := allowance (c:=c) p hc
  refine ⟨k,hk,?_⟩
  have hc0 : 0 < C := by linarith only [hc]
  filter_upwards [noArch (c:=c) p hc0, budgets p hc hk, count p c]
    with n ha hb hn
  intro pal P
  obtain ⟨bn,bf⟩ := hb (h n).log_le
  exact ⟨setup (h n) ha bn hn pal P.gn,
         setup (h n) ha bf (hn.trans (sqrt_le_sqrt bn.upper)) pal P.gf⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Graph
