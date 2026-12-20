module
public import OAI.NumberTheory.BSD.C05.Frame.Stage
public import OAI.NumberTheory.BSD.C05.Frame.Central.Paired
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Credit argument: from cheap boosting to score improvement

Sample a compression to m ≥ 1 columns. Its standard residue D' has
expectation the old D. Its paired residue R' has expectation at least D.
We want definite gain in score when refining this compression.
The credit is

  compressed score + R'/4 − η m * squared norm of compressed paired mean.

For small η and then large m, averaging this allows selection with
bounds on energy and bias (squared norm of paired mean) and cheap
conditions imposed. Boosting says that cheaply, given energy and m*bias
bounds, we can reduce D' by essentially R'/4.
For D ≥ d > 0, this gains a definite multiple of d in score.

This file also finishes the iteration assuming seeds for the initial gap.
-/

noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.GFrame
open scoped BSD.GFrame.Studio.Fast
open Filter

@[expose] public section

namespace Bench

/-- Residue on paired inputs. -/
def residueP (B : Bench) (s : B.State) : ℝ :=
  av (white B.ι) fun x => s.res (B.pc s (B.c (twin x))) ^ 2

structure Capped (B : Bench) (H : ℝ) (m : ℕ) : Prop where
  energy : B.energy ≤ H
  bias : m * B.bias ≤ H

/-- A refinement at the target level dropping standard residue
by essentially a quarter of the paired residue. -/
def Boost (B : Bench) (s : B.State) (n : ℕ) (ε : ℝ) : Prop :=
  ∃ t, Nonempty (Travel s t) ∧ B.Ready t n ∧
    B.residue t ≤ B.residue s - B.residueP s / 4 + ε

end Bench

/-- Boosting is cheap for large fixed column count, with false-block
parameter, bounds and output tolerances fixed. -/
def Boostable : Prop :=
  ∀ κ H : ℝ, 1 ≤ H → ∀ (n : ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ m in atTop, Cheap κ H m fun B s F => B.κ false = κ →
      (B.compress F).Capped H m → (B.compress F).Boost s n ε

def Seeds (B : ℕ → Bench) : Prop :=
  ∃ δ > 0, ∀ ε > 0, ∀ᶠ n in atTop,
    ∃ s : (B n).State, (B n).slope s ≤ ε ∧ δ ≤ (B n).gain s

end

private def cap (b : ℝ) : ℝ := 1 + (2*b+4)^2 * denom 2

private lemma cap_ge (b) : 1 ≤ cap b :=
  le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (denom_pos _).le)

private lemma cap_pos (b) : 0 < cap b := zero_lt_one.trans_le (cap_ge b)

namespace Bench

variable (B : Bench) (s : B.State)

private def credit (b : ℝ) (n : ℕ) (η : ℝ) (m : ℕ) : ℝ :=
  B.score s b n + B.residueP s / 4 - η * (m * B.bias)

variable [Palette] {b η : ℝ} {m : ℕ}

private lemma residueP_le : B.residueP s ≤ B.energyP := by
  unfold residueP energyP
  exact av_mono fun _ => pow_le_pow_left₀ (s.res_nonneg _) (B.res_pc_le ..) _

private lemma score_coercive (hb : 0 ≤ b) (n) :
    2 * B.score s b n + B.penalty n + 8 * B.energy ≤ cap b := by
  unfold score cap
  cash only [hb, B.gain_le s, B.residue_nonneg s, B.coercive n (2*b+4)]

private lemma score_le (hb : 0 ≤ b) (n) : B.score s b n ≤ cap b := by
  cash only [B.score_coercive s hb n, B.energy_nonneg, B.penalty_nonneg n, cap_pos b]

private lemma energy_penalty_le (hb : 0 ≤ b) {n} (h : 1 ≤ B.score s b n) :
    B.energy ≤ cap b ∧ B.penalty n ≤ cap b := by
  constructor <;> cash only [B.score_coercive s hb n, B.energy_nonneg, B.penalty_nonneg n, h]

private lemma credit_coercive (hb : 0 ≤ b) (hm : 1 ≤ η * m) (n) :
    2 * B.credit s b n η m + B.energy + η * (m * B.bias) ≤ cap b := by
  unfold credit
  cash only [B.score_coercive s hb n, B.residueP_le s, B.energyP_le, B.bias_nonneg, hm,
    B.energy_nonneg, B.penalty_nonneg n]

private lemma credit_le (hb : 0 ≤ b) (hm : 1 ≤ η * m) (n) :
    B.credit s b n η m ≤ cap b := by
  cash only [B.credit_coercive s hb hm n, B.energy_nonneg, hm, B.bias_nonneg, cap_pos b]

private lemma capped_of_credit (hb : 0 ≤ b) (hm : 1 ≤ η * m) {n}
    (h : 0 ≤ B.credit s b n η m) :
    B.Capped (max (cap b) (cap b / η)) m := by
  have hη : 0 < η := pos_of_mul_pos_left (zero_lt_one.trans_le hm) (by positivity)
  have c := B.credit_coercive s hb hm n
  refine ⟨le_max_of_le_left ?_, le_max_of_le_right ((le_div_iff₀' hη).mpr ?_)⟩
  · cash only [h, c, hm, B.bias_nonneg]
  · cash only [h, c, B.energy_nonneg]

private lemma credit_to_score {ε : ℝ} (hb : 0 ≤ b) (hη : 0 ≤ η)
    {n} (h : B.Boost s n ε) (m : ℕ) :
    ∃ t, B.Ready t n ∧ B.credit s b n η m - ε ≤ B.score t b n := by
  obtain ⟨t, ⟨r⟩, hr, hd⟩ := h
  refine ⟨t, hr, ?_⟩
  unfold credit score
  cash only [hb, B.gain_mono r, hd, hη, B.bias_nonneg, Nat.cast_nonneg (α := ℝ) m]

/-! ## Averaging -/

private lemma av_gain (hm : 0 < m) :
    av (cols B.ι m) (fun F => (B.compress F).gain s) = B.gain s := by
  refine B.compress_av (p := fun v => B.defect s v (-v)) hm (by fun_prop) (fun a ha v => ?_)
  rw [← smul_neg, B.defect_smul_left s ha, B.defect_smul_right s ha, sq, mul_assoc]

private lemma av_residue (hm : 0 < m) :
    av (cols B.ι m) (fun F => (B.compress F).residue s) = B.residue s := by
  refine B.compress_av (p := fun v => s.res (B.pc s v) ^ 2) hm (by fun_prop) (fun a ha v => ?_)
  rw [B.pc_smul s ha, s.res_dil ha, mul_pow]

private lemma av_residueP (m : ℕ) :
    av (cols B.ι m) (fun F => (B.compress F).residueP s) = radial m 2 * B.residue s := by
  refine shrink_paired (p := fun z => s.res (B.pc s (B.c z)) ^ 2)
    (by fun_prop) (fun a _ z => ?_)
  rw [B.quad_c.map_smul, B.pc_smul s (sq_nonneg _), s.res_dil (sq_nonneg _), mul_pow, ← pow_mul]

private lemma av_credit (hm : 0 < m) (n : ℕ)
    (hp : av (cols B.ι m) (fun F => (B.compress F).penalty n) ≤ (1 + η) * B.penalty n) :
    B.score s b n + B.residue s / 4 - η * B.penalty n - η * B.energy ≤
      av (cols B.ι m) (fun F => (B.compress F).credit s b n η m) := by
  simp only [credit, score, av_sub, av_add, av_div_const, av_const_mul,
    B.av_gain s hm, B.av_residue s hm, B.av_residueP s, B.av_bias hm]
  cash only [hp, radial_two_ge hm, B.residue_nonneg s]

private lemma slow_credit (b : ℝ) (n : ℕ) (η : ℝ) (m : ℕ) :
    Slow (fun F : Frame B.ι m => (B.compress F).credit s b n η m) := by
  have hr : Slow (fun F : Frame B.ι m => (B.compress F).residue s) := by
    change Slow (fun F => av (base (Fin m)) (fun z =>
      s.res (B.pc s (B.c ((shrink F).map z))) ^ 2))
    fun_prop
  have hp : Slow (fun F : Frame B.ι m => (B.compress F).residueP s) := by
    change Slow (fun F => av (white (Fin m)) (fun x =>
      s.res (B.pc s (B.c ((shrink F).map (twin x)))) ^ 2))
    fun_prop
  have hg : Slow (fun F : Frame B.ι m => (B.compress F).gain s) := by
    change Slow (fun F => av (base (Fin m)) (fun z =>
      B.defect s (B.c ((shrink F).map z)) (-B.c ((shrink F).map z))))
    fun_prop
  exact (((((Slow.const b).mul hg).sub hr).sub (B.slow_penalty m n)).add
    (hp.div_const 4)).sub ((Slow.const η).mul ((Slow.const _).mul B.slow_bias))

end Bench

variable [Palette]

/-- If boosting is cheap, high-credit selection implies progress. -/
private lemma Boostable.progress (h : Boostable) (κ : ℝ)
    {b d : ℝ} (hb : 0 ≤ b) (hd : 0 < d) : Progress κ b d := by
  intro n
  -- Set the bias price, and fix the resulting cap.
  let η := d / 32 / cap b
  have hη : 0 < η := div_pos (by positivity) (cap_pos b)
  have η_eq : η * cap b = d / 32 := div_mul_cancel₀ _ (cap_pos b).ne'
  let H := max (cap b) (cap b / η)
  have hH : 1 ≤ H := le_max_of_le_left (cap_ge b)
  -- Choose compression dimension.
  have large : ∀ᶠ m : ℕ in atTop, 1 ≤ η * m :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hη).eventually (eventually_ge_atTop 1)
  have he : 0 < d / 16 := by positivity
  obtain ⟨m, hm, hlarge, hpen, cheap⟩ := ((eventually_gt_atTop (0 : ℕ)).and (large.and
    ((Bench.eventually_penalty n hη).and (h κ H hH n _ he)))).exists
  -- Choose starting level to afford boosting with selection loss ≤ d/16.
  obtain ⟨N, sel⟩ := cheap.select (cap_pos b) he
  refine ⟨max n N, le_max_left .., fun B s hk hr hs hres => ?_⟩
  have hs' := hs.trans (B.score_anti s b (le_max_left ..))
  obtain ⟨hen, hp⟩ := B.energy_penalty_le s hb hs'
  have av_bound :
      B.score s b n + 3 * (d / 16) ≤
        av (cols B.ι m) (fun F => (B.compress F).credit s b n η m) := by
    refine le_trans ?_ (B.av_credit s hm n (hpen B))
    cash -zeta only [hen, hp, hη, η_eq, hres]
  obtain ⟨F, good, paid⟩ := sel B s hk (le_max_of_le_left hen)
    (hr.of_le (le_max_right ..)) _ (B.slow_credit s b n η m)
    (fun F => (B.compress F).credit_le s hb hlarge n)
    ((by linarith only [he, hs'] : d / 16 < B.score s b n + 3 * (d / 16)).trans_le av_bound)
  have hpaid : B.score s b n + 2 * (d / 16) ≤ (B.compress F).credit s b n η m :=
    le_trans (by linarith only [av_bound]) paid
  have hboost := good hk ((B.compress F).capped_of_credit s hb hlarge
    ((by linarith only [he, hs'] : 0 ≤ B.score s b n + 2 * (d / 16)).trans hpaid))
  obtain ⟨t, ht, gain⟩ := (B.compress F).credit_to_score s hb hη.le hboost m
  refine ⟨{ j := Fin m, change := shrink F }, t, ht, le_trans ?_ gain⟩
  cash -zeta only [B.score_anti s b (le_max_left n N), hpaid]

/-! ## Diagonalization -/

private lemma seed_scores {B : ℕ → Bench} (h : Inputs B) (seeds : Seeds B) :
    ∃ b > 0, ∀ n : ℕ, ∀ᶠ j in atTop, ∃ s : (B j).State,
      (B j).Ready s n ∧ 1 ≤ (B j).score s b n := by
  obtain ⟨δ, hδ, hd⟩ := seeds
  refine ⟨7/δ, by positivity, fun n => ?_⟩
  filter_upwards [hd (tol n) (tol_pos n), h.approx.pass n, h.second] with j hs hp he
  obtain ⟨s, hslope, hgain⟩ := hs
  refine ⟨s, ⟨hp, hslope⟩, ?_⟩
  unfold Bench.score
  have hr := ((B j).residue_le s).trans ((B j).energy_le he)
  cash only [hδ, hgain, hr, (B j).penalty_bound he n]

private lemma flat_of_scores {B : ℕ → Bench} {b : ℝ} (hb : 0 < b)
    (param : Parameters B)
    {s : ∀ n, (B n).State}
    (h : ∀ n, (B n).Ready (s n) n ∧ 1 ≤ (B n).score (s n) b n ∧
      (B n).residue (s n) ≤ tol n) :
    Flat B s := by
  have ready n := (h n).1
  have capBound n := (B n).energy_penalty_le (s n) hb.le (h n).2.1
  refine {
    toSteady := steady_of_ready s param ⟨cap b, fun n => (capBound n).1⟩ ready
    gain := ⟨1 / b, by positivity, Eventually.of_forall (fun n => ?_)⟩
    residue := squeeze_zero (fun n => (B n).residue_nonneg _) (fun n => (h n).2.2) tendsto_tol
    moment := ⟨cap b, cap_pos b, fun k hk => ?_⟩ }
  · have hscore := (h n).2.1
    unfold Bench.score at hscore
    cash only [hb, hscore, (B n).residue_nonneg (s n), (B n).penalty_nonneg n]
  · exact (eventually_ge_atTop k).mono fun n hn =>
      ((B n).moment_le_penalty hk (by omega : k ≤ n + 2)).trans
        (mul_le_mul_of_nonneg_right (capBound n).2 (denom_pos _).le)

public theorem Boostable.zeroResidual (boost : Boostable)
    (seeds : ∀ B, Inputs B → Seeds B) :
    ZeroResidual := by
  constructor
  intro B h
  obtain ⟨κ, hκ⟩ := h.params
  obtain ⟨b, hb, hseed⟩ := seed_scores h (seeds B h)
  have low (n : ℕ) :
      ∀ᶠ j in atTop, ∃ (A : Setup (B j).ι) (s : (B j).State),
        ((B j).pull A.change).Ready s n ∧
        1 ≤ ((B j).pull A.change).score s b n ∧
        ((B j).pull A.change).residue s ≤ tol n := by
    obtain ⟨N, hN⟩ := (boost.progress κ hb.le (tol_pos n)).iterate (tol_pos n)
      (fun A t => A.score_le t hb.le) n
    refine (hseed N).mono fun j hj => ?_
    obtain ⟨t, hr, hs⟩ := hj
    exact hN (B j) t (hκ j) hr hs
  obtain ⟨j, hj, good⟩ := extraction_forall_of_eventually low
  choose A s hs using good
  exact ⟨j, hj, A, s, flat_of_scores
    (B := fun n => (B (j n)).pull (A n).change) hb ⟨κ, fun i => hκ (j i)⟩ hs⟩

end OAI.NumberTheory.BSD.GFrame
