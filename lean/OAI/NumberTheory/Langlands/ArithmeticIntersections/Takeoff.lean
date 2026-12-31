module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Plot.Voyage
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Geo
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Survey.Measure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Bench.Cost

/-! # The root spike is cheap enough to start -/

set_option autoImplicit false
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open First Pave Bench Search

section
open _root_.Filter

public theorem Survey.small :
    ∀ᶠ n in UFrame.omega.f, Bench.Small n 1 := by
  filter_upwards [((Z_large.mono_left UFrame.omega_le_atTop).eventually
    (eventually_ge_atTop 4))] with n hn
  refine ⟨one_div_le_one_div_of_le (by norm_num) hn, ?_, zero_lt_one⟩
  unfold Search.Geo.yMax
  have hx : 1 ≤ (N n : ℝ) := Z1
  apply div_le_self zero_le_one
  exact one_le_pow₀ hx

public theorem Survey.T_large (g) : Tendsto (fun n => (T g n : ℝ)) UFrame.omega.f atTop := by
  refine (tendsto_atTop_mono (fun n => ?_) Z_large).mono_left UFrame.omega_le_atTop
  unfold Z
  exact_mod_cast show N n ≤ T g n by rw [T_eq]; exact le_self_pow₀ (N_pos n) (by omega)

end

namespace Plot.Season

variable {o : OrdFrame} {τ : PlaceTower} {F : GField} {M : Machine o τ}
    {m : o.Axes} {W : o.Width} {g n : ℕ} (P : Plot M F m W g n)
    (p : Cfg g n) {S : Type} [CompleteLattice S] [Ranked S]
    (H : Score P.L → Score S) (h : S → EReal)

local notation "w" => W.w * (F.d : ℝ)
local notation "b" => P.b 1

variable {P p H h} (t : P.Season p H h)
include t

public lemma rootFits (hs : Small n p.c) :
    ((b).geo w p.c).Fits p (P.tray p).spike :=
  t.seed.valid.fits hs t.δ_le (t.meter_lt 0).le (fun _ _ => (t.shape ..).sq)

omit t in
private lemma exp_le (l : Labels g n) :
    Real.exp (base g n (l 0)) ≤ tailBase g n ^ 2 := by
  rw [tailBase, sq, ← Real.exp_add, Real.exp_le_exp]
  have ht : 1 ≤ (T g n : ℝ) := by exact_mod_cast T_pos ..
  exact base_le.trans (by linarith [pow_le_pow_right₀ ht (by decide : 2 ≤ 4)])

public lemma cheap (ht : 2 * W.w ≤ T g n) (l k) :
    Cheap H h ((P.tray p).proxy l k) (tailBase g n ^ 2) := by
  let x := base g n (l 0)
  let s := (b).sites l
  have hr : rms ((b).spike p w x s k) = p.σ := by
    rw [rms, (t.shape ..).sq, mul_div_cancel_left₀ _ t.motor.rank.ne']
    exact Real.sqrt_sq (p.σ_pos t.cpos).le
  have := p.m_pos t.cpos
  have := t.width
  have := t.t
  refine (Bench.cheap t.motor.pos.le ?_ (t.file x s (sites_marked l) k)).mono ?_
  · positivity
  rw [hr, Cfg.Λ, mul_div_cancel₀ _ (p.σ_pos t.cpos).ne',
    div_le_iff₀ (mul_pos (by exact_mod_cast T_pos ..) (p.m_pos t.cpos))]
  calc
    _ = Real.exp x * ((1+tolerance n)*W.w*p.m) := by ring
    _ ≤ _ := by
      have htol : (1+tolerance n)*W.w ≤ T g n :=
        (mul_le_mul_of_nonneg_right (by linarith [t.tsmall]) t.width.le).trans ht
      gcongr
      exact exp_le l

end Plot.Season
end OAI.NumberTheory.Langlands.ArithmeticIntersections
