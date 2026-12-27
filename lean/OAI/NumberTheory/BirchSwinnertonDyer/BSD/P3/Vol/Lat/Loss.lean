module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Red

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.EvalFull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.EvalRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Rank.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.ExpDecay
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.FiniteRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Capacity


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Vol.Lat
open Probe Probe.RAb _root_.CategoryTheory CategoryTheory Real
open scoped ENNReal

universe u
variable {P : Probe.{u}}

private theorem part_cut {Z : P.RAb} {A B C D : Z.Part} (h : A - C ≤ D) :
    A ⊓ (B + C) ≤ (B ⊓ D) + C := by
  intro U x hx
  apply Part.of_loc
  apply ((Part.add_apply ..).mp hx.2).mono
  rintro V f ⟨y, z, hy, hz, eqn⟩
  rw [← eqn]
  refine Part.mem_add ⟨hy, h ?_⟩ hz
  have := Part.mem_sub (A.res f hx.1) hz
  rw [← eqn, add_sub_cancel_right] at this
  exact this

variable [P.Saturated]

private theorem shrink (X : Lat P) (s t : ℝ) :
    ENNReal.ofReal (X.dim * (t - 1 - s)) ≤
      X.ccost (exp s) + X.dcost (exp t) := by
  have dim_nn : 0 ≤ X.dim := by rw [← rank_id]; exact Hom.rank_nonneg _
  rw [ENNReal.ofReal_mul dim_nn, X.finite.ofReal_dim]
  rcases le_total (t-1) s with hs | hs
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hs), mul_zero]; exact zero_le
  have bound : exp (t-1) + exp s ≤ exp t := calc
    _ ≤ exp (t-1) + exp (t-1) := add_le_add le_rfl (exp_le_exp.mpr hs)
    _ ≤ exp (t-1) * exp 1 := by
      rw [← mul_two]
      gcongr
      linarith [add_one_le_exp 1]
    _ = _ := by rw [← exp_add, sub_add_cancel]
  have cut : X.arch.ball (exp (t-1)) - X.arch.ball (exp s) ≤ X.arch.ball (exp t) := by
    rw [sub_eq_add_neg, X.arch.gauge.neg_ball]
    exact le_trans (X.arch.gauge.add_ball (exp_pos _).le (exp_pos _).le)
      (X.arch.gauge.ball_mono bound)
  have lower := Ban.h_ball_lower X.arch (exp_pos (t-1)) (exp_pos s)
  rw [← exp_sub, log_exp] at lower
  refine lower.trans ((h_triangle_inf _ (X.L + X.arch.ball (exp s)) _).trans ?_)
  refine add_le_add (h_mono_left le_top _) ((h_mono_left (part_cut cut) _).trans ?_)
  simpa [dcost, Ban.dcost, Part.bot_eq_zero] using
    h_add_add_le (X.L ⊓ X.arch.ball (exp t)) (X.arch.ball (exp s)) 0 (X.arch.ball (exp s))

variable {X Y : Lat P}

private theorem shrink_image {g : X ⟶ Y} (I : Image g) (r : ℝ)
    (hr : 0 ≤ r) (le : r ≤ I.lat.dim) (x y z : ℝ) :
    ENNReal.ofReal (r * (y - 1 - (z + x))) ≤
      X.ccost (exp x) + (g.denom + ocost g.arch z) + Y.dcost (exp y) := by
  have dc := dcost_le_of_mono I.incl y y
  rw [sub_self, I.ocost_incl, I.integral_incl.denom_eq_zero, zero_add, zero_add] at dc
  have cc := ccost_le_of_epi I.proj x (z+x)
  rw [add_sub_cancel_right, I.ocost_proj, I.denom_proj] at cc
  refine le_trans ?_ ((shrink I.lat ..).trans (add_le_add cc dc))
  rw [ENNReal.ofReal_mul hr, ENNReal.ofReal_mul (hr.trans le)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal le) le_rfl

private theorem loss_image (f : X ⟶ Y) (m : ℕ) (hm : 0 < m)
    (I : Image ((m:ℚ)⁻¹ • f)) (a b c : ℝ) :
    ENNReal.ofReal (f.rank * (log m - (a+b+c+1))) ≤
      X.ccost (exp a) + (((m:ℚ)⁻¹ • f).denom + ocost f.arch c) + Y.dcost (exp (-b)) := by
  have fac : I.proj ≫ ((m : ℚ) • I.incl) = f := by
    rw [Linear.comp_smul, I.fac, smul_inv_smul₀]
    positivity

  have le : f.rank ≤ I.lat.dim := calc
    _ = Hom.rank (I.proj ≫ ((m : ℚ) • I.incl)) := congrArg _ fac.symm
    _ ≤ _ := (rank_comp_le_left ..).trans I.proj.rank_le_target
  rw [show log m - (a+b+c+1) = -b - 1 - (c - log m + a) by ring]
  refine (shrink_image I _ f.rank_nonneg le ..).trans
    (add_le_add (add_le_add le_rfl (add_le_add le_rfl ?_)) le_rfl)
  rw [smul_arch, ← Rat.cast_smul_eq_qsmul ℝ]
  refine ocost_smul _ _ ?_
  rw [Rat.cast_inv, Rat.cast_natCast, norm_inv, Real.norm_natCast,
    exp_sub, exp_log (by positivity), div_eq_mul_inv]
  exact (mul_comm ..).le

/-- Pointwise lower bound, in terms of costs and denominator.
No integrality of `f` required. -/
theorem Hom.loss (f : X ⟶ Y) (m : ℕ) (hm : 0 < m) (a b c : ℝ) :
    ENNReal.ofReal (f.rank * (log m - (a+b+c+1))) ≤
      X.ccost (exp a) + (((m:ℚ)⁻¹ • f).denom + ocost f.arch c) + Y.dcost (exp (-b)) := by
  exact loss_image f m hm (Lat.Hom.image _) a b c

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound
variable {J : Type*} {u : J → ℝ} {X Y : J → Lat P} {f : ∀ j, X j ⟶ Y j}

/-- Uniform loss bound. For integral maps, the denominator on
the right is exactly the image length on reduction. -/
theorem Tame.loss (hf : Tame u f) (hx : Controlled u X) (hy : Controlled u Y) :
    ∃ H : Growth, ∀ {t : ℝ}, 1 ≤ t → ∀ j, |u j| ≤ t → ∀ (m : ℕ), 0 < m →
      (f j).rank * (log m - H t) ≤
        ((m:ℚ)⁻¹ • f j).denom.toReal + 3*exp (-t) := by
  obtain ⟨A,hA⟩ := hx
  obtain ⟨B,hB⟩ := hy
  obtain ⟨C,hC⟩ := hf.arch_bound

  refine ⟨A+B+C+1, fun {t} ht j hj m hm => (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_⟩
  have ca := (hA t ht j hj).2
  simp only [Growth.add_apply, Growth.one_apply]
  have db := (hB t ht j hj).1
  refine le_trans ((f j).loss m hm (A t) (B t) (C t)) ?_
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
    ENNReal.ofReal_toReal ((m:ℚ)⁻¹ • f j).denom_ne_top]
  refine le_trans (add_le_add (add_le_add ca (add_le_add le_rfl (hC t ht j hj))) db) ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3),
    ENNReal.ofReal_ofNat, err, add_left_comm, add_assoc]
  exact le_of_eq (by ring)

end BSD.P3.Vol.Lat

namespace BSD.P3.Vol.Lat
universe u
open _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log Real

variable {P : Probe.{u}} [P.Saturated] (W : Lat P)
  {I : Type} {u : I → ℝ}
  {X Y : I → Raw W.A} {f : ∀ i, X i ⟶ Y i}

theorem plotA_loss (hd : W.dim = 1) (hw : W.IsControlled)
    (hx : W.plotA.Good (.basic u) (fun i => (X i).proj))
    (hy : W.plotA.Good (.basic u) (fun i => (Y i).proj))
    (hf : W.plotA.Good (.basic u) (fun i => (f i).matrix)) :
    ∃ H : Growth, ∀ {t : ℝ}, 1 ≤ t → ∀ i, |u i| ≤ t → ∀ (m : ℕ), 0 < m →
      (W.logRankA hd).raw (f i) * (log m - H t) ≤
        ((m:ℚ)⁻¹ • W.evalA.map (f i)).denom.toReal + 3*exp (-t) := by
  have hf' : Tame u (fun i => W.evalA.map (f i)) := tame_evalRaw hf
  obtain ⟨H,hH⟩ := hf'.loss
    (controlled_evalRaw_basic hw hx) (controlled_evalRaw_basic hw hy)
  refine ⟨H, fun {_} ht i hi m hm => ?_⟩
  rw [Rank.raw, logRankA, rankOf_matrix]
  exact hH ht i hi m hm

open Filter Topology

private lemma big (H : Growth) {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    ∀ᶠ t : ℝ in atTop, 2 * (1 + H t) ≤ c * exp (r*t) := by
  have hu : Poly id (fun t => 2 * (1 + H t)) :=
    (Poly.const _ 2).mul ((Poly.const _ 1).add ((Poly.refl id).growth H))
  filter_upwards [(hu.tendsto_mul_exp tendsto_id hr).eventually (eventually_lt_nhds hc)]
    with t ht
  apply (div_le_iff₀ (exp_pos _)).mp
  rw [div_eq_mul_inv, ← exp_neg, ← neg_mul]
  exact ht.le

theorem eventually_plotA_loss (hd : W.dim = 1) (hw : W.IsControlled)
    (hx : W.plotA.Good (.basic u) (fun i => (X i).proj))
    (hy : W.plotA.Good (.basic u) (fun i => (Y i).proj))
    (hf : W.plotA.Good (.basic u) (fun i => (f i).matrix))
    {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    ∀ᶠ t : ℝ in atTop, ∀ i, |u i| ≤ t →
      ∀ (m : ℕ), 0 < m → c * exp (r*t) ≤ log m →
      let B := ((m:ℚ)⁻¹ • W.evalA.map (f i)).denom.toReal + 3*exp (-t)
      (W.logRankA hd).raw (f i) ≤ B ∧
        (W.logRankA hd).raw (f i) * log m ≤ 2 * B := by

  obtain ⟨H,hH⟩ := W.plotA_loss hd hw hx hy hf
  filter_upwards [eventually_ge_atTop 1, big H hc hr] with t ht h
  intro i hi m hm hm' B
  have hh := h.trans hm'
  have nn := (W.logRankA hd).raw_nonneg (f i)
  have loss := hH ht i hi m hm
  constructor
  · exact (le_mul_of_one_le_right nn (by linarith [H.nonneg t])).trans loss
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left loss (by norm_num : (0:ℝ) ≤ 2))
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) nn

end BSD.P3.Vol.Lat

end OAI.NumberTheory.BirchSwinnertonDyer
