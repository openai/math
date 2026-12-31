module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Shell.Interface
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Slow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Carve.GasAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CylLocUltra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityBounds

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.PRSVacuumConeShellMask
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Dub.Norms
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz

/-!
# Right-end calculus

Vanishing here is qualitative: a field tends to zero down the right
end of the cylinder. We will leave ample regularity margin so that this
controls jets too (by local compactness). Develop calculus with the
slow cutoffs of `Slow`, in particular a commutation property with the
linearized matter stress tensor. Finally, show that fields can be
trimmed to the right end without blowing up costs, even in the
multi-scale spaces for vacuum Picard iteration.

Only **ordinary** fields are needed in these lemmas. Indeed even in
working on the statistical problem, we can push cutoffs arbitrarily
far out after choosing the entire frequency setup. We reason about
"arbitrarily far" conveniently by ultrapower (this use is internal
relative to the statistical problem).

Second half: comparing differential expressions under fading
changes; effects of a weight; a class of linearized expressions
compatible with these cutoffs and changes.

Endpoints:
* `cut_yG`: trimming without losing derivatives (nor constants by
  more than arbitrarily little). We even allow passing between two
  compatible backgrounds.
* `Regular.tailOp`: decay inheritance and commutation for the model
  operator, used both to design the offset and to test the invariant.
* `Regular.fits`: if a trial matches target inputs, the residual
  decays.

Cf. the matching problem of PRS I.I.4.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Shell

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Ultra Cyl Stat Stat.D Render
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped Render.ModuleShortcut

open _root_.Filter
open scoped Topology

section
open scoped FilterAll

variable {n : ℕ}

abbrev Right : Filter (V n) := comap rad atTop

theorem rad_right : Tendsto (rad (n := n)) Right atTop := tendsto_comap

theorem ell_right : Tendsto (ell (n := n)) Right atTop :=
  Real.tendsto_log_atTop.comp rad_right

theorem punctured_right : ∀ᶠ x : V n in Right, x ≠ 0 :=
  (rad_right.eventually (eventually_gt_atTop 0)).mono fun _ h => rad_pos_iff.mp h

theorem neighborhood_right {P : V n → Prop} (h : ∀ᶠ x in Right, P x) :
    ∀ᶠ x in Right, ∀ᶠ y in 𝓝 x, P y := by
  obtain ⟨r, hr⟩ := eventually_atTop.1 (eventually_comap.1 h)
  filter_upwards [rad_right.eventually (eventually_gt_atTop r)] with x hx
  exact (continuous_rad.continuousAt.eventually (lt_mem_nhds hx)).mono
    fun _ hy => hr _ hy.le _ rfl

variable {x : Hy (V n)}

theorem right_of_ell (he : Near atTop (ell x)) : Near Right x := by
  have hx : Ev (x ≠ 0) := by
    filter_upwards [near_atTop.mp he 1] with _ h hh
    norm_num [hh, ell] at h
  exact tendsto_comap_iff.mpr <|
    (Real.tendsto_exp_atTop.comp he.tendsto).congr'
      (hx.mono fun h => Real.exp_log (rad_pos_iff.mpr h))

theorem aft_right (m : ℕ) : ∀ᶠ y : V n in Right, Slow.aft m y = 1 := by
  obtain ⟨r, hr⟩ := Slow.aft_right (n := n) m
  exact (punctured_right.and (ell_right.eventually (eventually_ge_atTop r))).mono
    fun _ h => hr h.1 h.2

/-- An infinite natural, for purposes of internal proofs only.
It has no relationship to the statistical frequency. -/
def far [UIdx] : ℕ := UIdx.index

theorem far_near : Near atTop far := near_atTop.mpr ev_index

attribute [irreducible] far

theorem far_top : Near atTop (Nat.cast (R := ℝ) far) :=
  far_near.map tendsto_natCast_atTop_atTop

theorem aft_left (hx : ¬ Near Right x) : Ev (Slow.aft far x = 0) := by
  by_contra h
  have hh := ev_not.mpr h
  apply hx
  apply right_of_ell
  refine near_atTop.mpr fun r => ?_
  filter_upwards [near_atTop.mp far_top r, hh] with _ hr hh
  exact hr.trans (le_of_not_ge fun h => hh (Slow.aft_left h))

theorem near_zero {E : Type*} [SeminormedAddCommGroup E] {w : Hy E} :
    Near (𝓝 0) w ↔ ‖w‖ ≺₀ 1 := by
  rw [Near, Metric.tendsto_nhds, Little]
  simp only [abs_norm, abs_one, mul_one, dist_zero_right]
  constructor
  · exact fun h _ he => (h _ he).mono fun _ => le_of_lt
  · exact fun h _ he => (h (half_pos he)).mono fun hx => lt_of_le_of_lt hx (half_lt_self he)

variable {k j : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem aft_bound (m : Hy ℕ) (n k : ℕ) :
    Slow.aft (n := n) m ≲g[cdGauge k] 1 := by
  obtain ⟨C, h⟩ := Slow.aft_cd n k
  exact ⟨C, .of_forall (h _), .const _⟩

variable {μ : Hy (V n → ℝ)} {f g : V n → E}

theorem mask_cd {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [hR : GRel R b]
    (hm : GBound R (cdGauge k) μ 1) (hf : (cdGauge k).mem f) :
    GBound R (cdGauge k) (μ • f) 1 := by
  obtain ⟨C, h⟩ := hf
  refine hm.map_const_factor (2^k * C) (.of_forall fun t ht => ?_)
  rw [mul_right_comm]
  exact CdBall.smul ht h

/-- Restriction toward the right end. -/
def trim {E : Type*} [SMul ℝ E] (m : ℕ) (f : V n → E) : V n → E :=
  Slow.aft (n := n) m • f

theorem aft_cd (hf : (cdGauge k).mem f) :
    trim far f ≲g[cdGauge k] 1 :=
  mask_cd (aft_bound _ _ _) hf

theorem lower_cd (hf : (cdGauge k).mem f) (hle : j ≤ k) : (cdGauge j).mem f :=
  hf.imp fun _ h => CdBall.lower h hle

section

variable {F : Hy (V n → E)}

theorem interp [FiniteDimensional ℝ E] (hf : F ≲g[cdGauge k] 1) (hle : j < k)
    (h : ∀ (i : Hy ℤ) (x : V n), ‖scroll i F x‖ ≺₀ 1) :
    F ≺₀g[cdGauge j] 1 :=
  (cdGauge_localPair hle).vanish hf fun i =>
    tendsto_pi_nhds.mpr fun x => near_zero.mpr (h i x)

theorem eval_bound (hf : F ≲g[cdGauge k] 1) (x : Hy (V n)) :
    ‖F x‖ ≲ 1 :=
  Budget.bound_base.mp (gbound_ofNorm_iff.mp
    (hf.map (.of_forall fun _ h => CdBall.eval h _)))

theorem eval_tiny (hf : F ≺₀g[cdGauge k] 1) (x : Hy (V n)) :
    ‖F x‖ ≺₀ 1 :=
  Budget.little_base.mp (gbound_ofNorm_iff.mp
    (hf.map (.of_forall fun _ h => CdBall.eval h _)))

end

theorem trim_right {F : Type*} [AddCommMonoid F] [Module ℝ F]
    (m : ℕ) (f : V n → F) : trim m f =ᶠ[Right] f :=
  (aft_right m).mono fun _ h => by rw [trim, Pi.smul_apply', h, one_smul]

theorem right_dy {i : Hy ℤ} {x : V n} :
    Near Right (dy i x) ↔ Near atTop (shift i) ∧ x ≠ 0 := by
  constructor
  · intro h
    have hx : x ≠ 0 := by
      rintro rfl
      have : Ev (dy i (0 : V n) ≠ 0) := h.ev punctured_right
      simp [ev_const] at this
    refine ⟨?_, hx⟩
    have he := (h.map ell_right).tendsto
    simp only [ell_dy hx] at he
    simpa only [Near, ← add_assoc, neg_add_cancel, zero_add] using
      tendsto_atTop_add_const_left _ (-ell x) he
  · rintro ⟨hi, hx⟩
    apply right_of_ell
    simp only [ell_dy hx]
    exact tendsto_atTop_add_const_left _ _ hi.tendsto

namespace Fade0

omit [NormedSpace ℝ E] in section

protected theorem tendsto (h : Fade0 f) : Tendsto f Right (𝓝 0) := h

protected theorem tiny (h : Fade0 f) (hx : Near Right x) : ‖f x‖ ≺₀ 1 :=
  near_zero.mp (hx.map h)

protected theorem congr (h : Fade0 f) (hg : f =ᶠ[Right] g) : Fade0 g :=
  h.tendsto.congr' hg

protected theorem zero : Fade0 (0 : V n → E) := tendsto_const_nhds

protected theorem add (hf : Fade0 f) (hg : Fade0 g) : Fade0 (f + g) := by
  simpa only [add_zero] using! hf.tendsto.add hg.tendsto

protected theorem sub (hf : Fade0 f) (hg : Fade0 g) : Fade0 (f - g) := by
  simpa only [sub_zero] using! hf.tendsto.sub hg.tendsto

theorem of_approx
    (h : ∀ ε : ℝ, 0 < ε → ∃ g, Fade0 g ∧ ∀ x, ‖f x - g x‖ ≤ ε) : Fade0 f := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨g, hg, h⟩ := h _ (half_pos he)
  filter_upwards [Metric.tendsto_nhds.mp hg _ (half_pos he)] with x hx
  apply (dist_triangle _ (g x) _).trans_lt
  exact (add_lt_add_of_le_of_lt ((dist_eq_norm ..).le.trans (h x)) hx).trans_eq
    (add_halves _)

end

variable [FiniteDimensional ℝ E]

theorem tiny_trim_of_shift (hf : (cdGauge k).mem f) (hle : j < k)
    (h : ∀ i : Hy ℤ, Near atTop (shift i) → ∀ x, x ≠ 0 → ‖scroll i f x‖ ≺₀ 1) :
    Shell.trim far f ≺₀g[cdGauge j] 1 := by
  refine interp (aft_cd hf) hle fun i x => ?_
  let y : Hy (V n) := dy i x
  change ‖Slow.aft far y • f y‖ ≺₀ 1
  by_cases hy : Near Right y
  · obtain ⟨hi, hx⟩ := right_dy.mp hy
    have hs : ‖f y‖ ≺₀ 1 := h i hi x hx
    simpa only [norm_smul, one_mul] using
      (eval_bound (aft_bound far n 0) y).mul_little hs
  have he : Ev (‖Slow.aft far y • f y‖ = 0) := by
    filter_upwards [aft_left hy] with _ h
    rw [h, zero_smul, norm_zero]
  exact (Bound.of_ev_eq he).trans_little .zero

/-- Decay follows from the local profile condition: fields translated
by dyadic steps to the right tend pointwise to zero. -/
theorem of_shift (hf : (cdGauge 1).mem f)
    (h : ∀ i : Hy ℤ, Near atTop (shift i) → ∀ x, ‖scroll i f x‖ ≺₀ 1) :
    Fade0 f := by
  have hb := tiny_trim_of_shift hf Nat.zero_lt_one (fun i hi x _ => h i hi x)
  refine Metric.tendsto_nhds.mpr fun ε he => ev_const.mp ?_
  have hb := (cdGauge_evValid 0).little_one.mp hb _ (half_pos he)
  filter_upwards [hb] with _ hb
  filter_upwards [trim_right far f] with x hx
  rw [dist_zero_right, ← hx]
  exact (CdBall.eval hb _).trans_lt (half_lt_self he)

theorem tiny_trim (h : Fade0 f) (hf : (cdGauge k).mem f) (hle : j < k) :
    Shell.trim far f ≺₀g[cdGauge j] 1 :=
  tiny_trim_of_shift hf hle fun _ hi _ hx => h.tiny (right_dy.mpr ⟨hi, hx⟩)

theorem trim_exists (h : Fade0 f) (hf : (cdGauge k).mem f) (hle : j < k)
    {ε : ℝ} (he : 0 < ε) : ∃ m, cdGauge j (trim m f) ε := by
  have hh := (cdGauge_evValid j).little_one.mp (h.tiny_trim hf hle) ε he
  exact ev_const.mp (hh.mono fun h => ⟨_, h⟩)

/-- Decay of jets off the top level. -/
theorem tail (h : Fade0 f) (hf : (cdGauge k).mem f) (hle : j < k)
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ x in Right, cnorm j f x ≤ ε := by
  obtain ⟨m, hm⟩ := h.trim_exists hf hle he
  filter_upwards [punctured_right, neighborhood_right (trim_right m f).symm]
    with x hx hc
  rw [cnorm_congr hc]
  exact hm.bound hx

end Fade0

/-! ## Freezing the cutoff -/

/-- Local decomposition of the very slow cutoff into a scalar and
an error. On windows bounded above we can even use the scalar zero. -/
structure Thaw (w t : Hy ℝ) (e : Hy (V n → ℝ)) : Prop where
  tiny (k : ℕ) : e ≺₀g[cdGauge k] 1
  agree (A : ℝ) : Ev (∀ x, x ≠ 0 → |ell x - w| ≤ A → Slow.aft far x = t + e x)

/-- The frozen scalar can be shared across fields on different
cylinders (needed e.g. between a launch and a spacetime metric). -/
structure Freeze (w t : Hy ℝ) : Prop where
  abs_le : Ev (|t| ≤ 1)
  left : ¬ Near atTop w → Ev (t = 0)
  thaw (n : ℕ) : ∃ e : Hy (V n → ℝ), Thaw w t e

theorem freeze (w : Hy ℝ) : ∃ t : Hy ℝ, Freeze w t := by
  by_cases hw : Near atTop w
  · obtain ⟨C, h⟩ := Slow.aft_freeze
    obtain ⟨t, h⟩ := ev_exists.mp (Ev.of_forall (h far w))
    refine ⟨t, (ev_and.mp h).1, fun hn => (hn hw).elim, fun n => ?_⟩
    obtain ⟨e, h⟩ := ev_exists.mp (h.mono fun h => h.2 n)
    refine ⟨e, fun k => ⟨_, h.mono fun h => h.1 k, Budget.little_base.mpr ?_⟩, fun A => ?_⟩
    · have ht := (far_near.map (tendsto_add_atTop_nat 1)).map
        (tendsto_const_div_atTop_nhds_zero_nat (C n k))
      simp only [Nat.cast_add, Nat.cast_one] at ht
      exact (abs_same _).2.trans_little (near_zero.mp ht)
    · exact filter_all _ => fun x hx ha => (¡h).2 x hx (ha.trans ¡(near_atTop.mp far_top A))
  refine ⟨0, .of_forall (by simp), fun _ => .of_forall rfl, fun n =>
    ⟨0, fun k => (cdGauge_evValid k).zero, fun A => ?_⟩⟩
  obtain ⟨r, h⟩ := not_forall.mp (mt near_atTop.mpr hw)
  filter_upwards [near_atTop.mp far_top (A+r), ev_not.mpr h] with _ hr h x _ ha
  rw [Pi.zero_apply, zero_add]
  apply Slow.aft_left
  exact ((sub_le_iff_le_add.mp (le_trans (le_abs_self _) ha)).trans
    (add_le_add le_rfl (le_of_not_ge h))).trans hr

variable {w t : Hy ℝ}

theorem Freeze.bdd (h : Freeze w t) : t ≲ 1 :=
  .of_abs_le (h.abs_le.mono fun h => h.trans (le_abs_self _))

section

variable {F : Type*} [AddCommMonoid F] [Module ℝ F]

theorem Thaw.split (h : Thaw w t μ) (A : ℝ) (f : V n → F) :
    Ev (∀ x, x ≠ 0 → |ell x - w| ≤ A →
      trim far f x = (t • f + μ • f) x) := by
  filter_upwards [h.agree A] with _ h x hx ha
  rw [trim, Pi.smul_apply', Pi.add_apply, Pi.smul_apply, Pi.smul_apply',
    h x hx ha, add_smul]

theorem Thaw.germ (h : Thaw (ell x) t μ) (hx : Ev (x ≠ 0)) (f : V n → F) :
    Ev (trim far f =ᶠ[𝓝 x] t • f + μ • f) := by
  filter_upwards [hx, h.split 1 f] with _ hx h
  have he := (contDiffAt_ell (m := 0) hx).continuousAt
  have hb := Metric.tendsto_nhds.mp he 1 one_pos
  filter_upwards [eventually_ne_nhds hx, hb] with y hy hb
  exact h _ hy ((Real.dist_eq ..) ▸ hb.le)

theorem Thaw.dy {i : Hy ℤ} (h : Thaw (shift i) t μ) {f : V n → F}
    (hf : f 0 = 0) (x : V n) :
    Ev (trim far f (dy i x) = (t • f + μ • f) (dy i x)) := by
  filter_upwards [h.split |ell x| f] with _ h
  by_cases hx : x = 0
  · rw [hx, dy_of_zero, trim, Pi.smul_apply', Pi.add_apply, Pi.smul_apply,
      Pi.smul_apply', hf, smul_zero, smul_zero, smul_zero, add_zero]
  exact h _ ((dy_eq_zero _).not.mpr hx) (by rw [ell_dy hx, add_sub_cancel_right])

end

theorem Freeze.shift_tiny {i : Hy ℤ} (h : Freeze (shift i) t)
    (hf : (cdGauge k).mem f) (x : V n) :
    ‖scroll i (trim far f - t • f) x‖ ≺₀ 1 := by
  obtain ⟨μ, hm⟩ := h.thaw n
  have hz := hf.choose_spec.isCd.at_zero
  refine (Bound.of_ev_eq ?_).trans_little (eval_tiny (mask_cd (hm.tiny k) hf) (dy i x))
  filter_upwards [hm.dy hz x] with _ hy
  change ‖trim far f (dy i x) - (t • f) (dy i x)‖ = _
  rw [hy, Pi.add_apply, add_sub_cancel_left]

/-! ## Gas stress -/

open Render.Gas

variable {F : Phase n} {l : ℕ}

theorem mask_phase {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [hR : GRel R b]
    (hm : GBound R (cdGauge k) μ 1) (hf : (phaseGauge l k).mem F) :
    GBound R (phaseGauge l k) (μ • F) 1 := by
  obtain ⟨C, h⟩ := hf
  refine hm.map_const_factor (2^k * C) (.of_forall fun t ht => ?_)
  rw [mul_right_comm]
  exact PhaseBall.lmul h ht

theorem aft_phase (hf : (phaseGauge l k).mem F) :
    trim far F ≲g[phaseGauge l k] 1 :=
  mask_phase (aft_bound _ _ _) hf

theorem Freeze.shift_tiny_phase {i : Hy ℤ} (h : Freeze (shift i) t)
    (hf : (phaseGauge l k).mem F) (x : V n) (p : V 3) :
    scroll i (trim far F - t • F) x p ≺₀ 1 := by
  obtain ⟨μ, hm⟩ := h.thaw n
  have hz := hf.choose_spec.isPhase.at_zero
  obtain ⟨r, hr, ht⟩ := mask_phase (hm.tiny k) hf
  refine (Bound.of_abs_le ?_).trans_little (Budget.little_base.mp ht)
  filter_upwards [hr, hm.dy hz x] with _ hr hy
  change |(trim far F (dy i x) - (t • F) (dy i x)) p| ≤ _
  rw [hy, Pi.add_apply, add_sub_cancel_left]
  exact hr.abs_le.trans (le_abs_self _)

def trimSeed (m : ℕ) (e : Seed) : Seed := (trim m e.1, trim m e.2)

variable {d : Core} {e e' : Seed}

theorem aft_seed (he : (srcG 1 k).mem e) :
    trimSeed far e ≲g[srcG 1 k] 1 :=
  ((cdGauge_evValid k).prod_iff phaseGauge_valid.evValid).mpr
    ⟨aft_cd (he.imp fun _ h => h.1), aft_phase (he.imp fun _ h => h.2)⟩

theorem lower_src (he : (srcG 1 k).mem e) (hle : j ≤ k) : (srcG 1 j).mem e :=
  he.imp fun _ => srcG_lower hle

section

variable (hd : Calendar.Solo l d)
include hd

theorem mist_sub (he : (srcG 1 8).mem e) (he' : (srcG 1 8).mem e') :
    dStressSeed d.1 (e - e') = dStressSeed d.1 e - dStressSeed d.1 e' := by
  have h := hd.law.add (srcG_valid.sub_mem he he') he'
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq (congrArg Prod.snd h.symm)

theorem mist_mem (he : (srcG 1 k).mem e) (le : j ≤ l) (hk : 8 ≤ k) (hjk : j+3 ≤ k) :
    (cdGauge j).mem (dStressSeed d.1 e) := by
  obtain ⟨C, h⟩ := hd.cost j le
  exact ⟨_, h.2 _ _ (lower_src he hk) (srcG_lower hjk he.choose_spec)⟩

theorem mist_fade (hl : 1 ≤ l) (hloc : Carve.GasLocal d.1)
    (he : (srcG 1 12).mem e) (hg : Fade0 e.1) (hH : ∀ p, Fade0 (fun x => e.2 x p)) :
    Fade0 (dStressSeed d.1 e) := by
  refine .of_shift (mist_mem hd he hl (by decide) (by decide)) fun i hi => ?_
  refine hloc i e (srcG_valid.bound_const he) (fun x => ?_) (fun y p => ?_)
  · change ‖e.1 (dy i x)‖ ≺₀ 1
    by_cases hx : x = 0
    · simp only [hx, dy_of_zero, he.choose_spec.1.isCd.at_zero, norm_zero]
      exact .zero
    exact hg.tiny (right_dy.mpr ⟨hi, hx⟩)
  · change e.2 (dy i y) p ≺₀ 1
    by_cases hy : y = 0
    · simp only [hy, dy_of_zero, he.choose_spec.2.isPhase.at_zero, Pi.zero_apply]
      exact .zero
    exact (abs_same _).2.trans_little ((hH p).tiny (right_dy.mpr ⟨hi, hy⟩))

/-- Stress commutes asymptotically with the cutoffs. The essential point
is that, as seen from any band, replacing the cutoff by the local scalar
changes the response negligibly (`Carve.GasLocal`). -/
theorem mist_comm (hloc : Carve.GasLocal d.1)
    (he : (srcG 1 k).mem e) (hle : j+1 ≤ l) (hk : 12 ≤ k) (hjk : j+4 ≤ k) :
    dStressSeed d.1 (trimSeed far e) - trim far (dStressSeed d.1 e)
      ≺₀g[cdGauge j] 1 := by
  have hk8 : 8 ≤ k := (by decide : 8 ≤ 12).trans hk
  have hm := mist_mem hd he hle hk8 hjk
  have ha := aft_seed he
  have hb : dStressSeed d.1 (trimSeed far e) ≲g[cdGauge (j+1)] 1 := by
    obtain ⟨C, h⟩ := hd.cost _ hle
    exact ha.map_const_factor C (.of_forall fun _ hg =>
      h.2 _ _ ⟨_, srcG_lower hk8 hg⟩ (srcG_lower hjk hg))
  refine interp ((cdGauge_evValid _).sub hb (aft_cd hm)) (Nat.lt_succ_self _) fun i x => ?_
  obtain ⟨t, ht⟩ := freeze (shift i)
  have hu : trimSeed far e - t • e ≲g[srcG 1 12] 1 := by
    have hg := lower_src he hk
    refine srcG_valid.evValid.sub (aft_seed hg) ?_
    simpa only [one_mul] using srcG_valid.evValid.smul (Budget.bound_base.mpr ht.bdd)
      (srcG_valid.bound_const hg)
  have hl := hloc i _ hu (ht.shift_tiny (he.imp fun _ h => h.1))
    (ht.shift_tiny_phase (he.imp fun _ h => h.2)) x
  have hr := ht.shift_tiny hm x
  have hv := (near_zero.mpr hl).tendsto.sub (near_zero.mpr hr).tendsto
  rw [sub_zero] at hv
  refine near_zero.mp (hv.congr' ?_)
  have he8 := lower_src he hk8
  filter_upwards [ha.mem] with _ ha
  have hs : dStressSeed d.1 (t • e) = t • dStressSeed d.1 e :=
    congrArg Prod.snd (hd.law.smul he8 _)
  rw [mist_sub hd (lower_src ha hk8) (srcG_valid.smul_mem _ he8), hs,
    ← Pi.sub_apply, ← map_sub, sub_sub_sub_cancel_right]

end

/-! ## Respecting the norm

Trimming with arbitrarily small increase in cost in cutoff-friendly
parts of the Picard spaces. Freeze near each norm-testing window. -/

variable {r R N : ℝ}

theorem Freeze.pay {X : Type*} [AddCommGroup X] [Module ℝ X]
    {p : Gauge X} {a : X} {b : Hy X} (ht : Freeze w t)
    (hp : p.Valid) (ha : p a r) (hb : b ≺₀g[p] 1) (hr : r < R) :
    Ev (p (t • a + b) R) := by
  filter_upwards [ht.abs_le, hp.evValid.little_one.mp hb _ (sub_pos.mpr hr)] with _ h hg
  refine hp.mono (hp.add (hp.smul t ha) hg) ?_
  exact (add_le_add (mul_le_of_le_one_left (hp.nonneg ha) h) le_rfl).trans_eq
    (add_sub_cancel ..)

theorem cut_cd (hf : cdGauge k f r) (hr : r < R) :
    Ev (cdGauge k (trim far f) R) := by
  have hb : Ev (∀ x, x ≠ 0 → cnorm k (trim far f) x ≤ R) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    obtain ⟨t, ht⟩ := freeze (ell x)
    obtain ⟨e, he⟩ := ht.thaw n
    have ha := ht.pay (cdGauge_valid _) hf (mask_cd (he.tiny k) ⟨_, hf⟩) hr
    filter_upwards [hx, ha, he.germ hx f] with _ hx ha hc
    rw [cnorm_congr hc]
    exact ha.bound hx
  filter_upwards [hb, (aft_cd ⟨_, hf⟩).mem] with _ hb hf'
  exact ⟨hf'.choose_spec.isCd, hf.nonneg.trans hr.le, hb _⟩

private theorem pnorm_congr {G : Phase n} {x : V n} {p : V 3}
    (h : F =ᶠ[𝓝 x] G) : pnorm k F x p = pnorm k G x p := by
  have ht : Tendsto (fun z => rad x • z.1) (𝓝 (dir x, p)) (𝓝 x) := by
    simpa only [Pi.smul_apply', rad_smul_dir] using!
      ((continuous_const (y := rad x)).smul continuous_fst).tendsto (dir x, p)
  refine jnorm_congr ?_
  exact (ht.eventually h).mono fun z hz => congrFun hz z.2

theorem cut_phase (hf : phaseGauge l k F r) (hr : r < R) :
    Ev (phaseGauge l k (trim far F) R) := by
  have hb : Ev (∀ x, x ≠ 0 → ∀ p, pnorm k (trim far F) x p ≤ R) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    obtain ⟨t, ht⟩ := freeze (ell x)
    obtain ⟨e, he⟩ := ht.thaw n
    have ha := ht.pay phaseGauge_valid hf (mask_phase (he.tiny k) ⟨_, hf⟩) hr
    filter_upwards [hx, ha, he.germ hx F] with _ hx ha hc p
    rw [pnorm_congr hc]
    exact ha.bound hx
  filter_upwards [hb, (aft_phase ⟨_, hf⟩).mem] with _ hb hf'
  exact ⟨hf'.choose_spec.isPhase, hf.nonneg.trans hr.le, fun hx => hb _ hx _⟩

theorem cut_scC (hN : 0 < N) (hf : scC N k f r) (hr : r < R) :
    Ev (scC N k (trim far f) R) := by
  simp only [scC_ball hN] at hf ⊢
  exact (eventually_all_finite (Set.finite_Iic k)).mpr fun j hj =>
    cut_cd (hf j hj) (mul_lt_mul_of_pos_left hr (pow_pos hN _))

/-- Exact agreement on every ordinary-width band about a given center. -/
def Overlay {X : Type*} (w : Hy ℝ) (a b : Hy (V n → X)) : Prop :=
  ∀ A : ℝ, Ev (∀ x, x ≠ 0 → |ell x - w| ≤ A → a x = b x)

theorem Thaw.overlay (h : Thaw w t μ) (f : V n → E) :
    Overlay w (trim far f) (t • f + μ • f) :=
  fun A => h.split A f

def beltWidth : ℝ := max (-shift (-6)) (shift (-3))

theorem in_spot {x : V n} (h : x ∈ spotBand) : |ell x| ≤ beltWidth :=
  abs_le.mpr ⟨(neg_le.mp (le_max_left ..)).trans h.2.1, h.2.2.trans (le_max_right ..)⟩

theorem Overlay.spot {a b : Hy (V n → E)} {i : Hy ℤ}
    (h : Overlay (shift i) a b) : Ev (spot i a = spot i b) := by
  filter_upwards [h beltWidth] with _ h
  refine look_congr _ fun y hy => ?_
  have hy := support_spotIn hy
  refine h _ ((dy_eq_zero _).not.mpr hy.1) ?_
  rw [ell_dy hy.1, add_sub_cancel_right]
  exact in_spot hy

section

open Micro

variable [DilationAPI] [TorBoxAPI]
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] {a : V n → X} {s q : ℝ}

theorem Thaw.mul_loc (h : Thaw w t μ) (ha : (hLoc s).mem a) :
    μ • a ≺₀g[hLoc s] 1 := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max (n/2 : ℝ) (max s (-s)))
  have hp : SobProd n k s s := by
    obtain ⟨hn, hs⟩ := max_lt_iff.mp hk
    obtain ⟨hs, hs'⟩ := max_lt_iff.mp hs
    exact .inl ⟨(neg_lt_iff_pos_add.mp hs').le, hs.le, le_rfl,
      by rwa [add_sub_cancel_right]⟩
  simpa only [one_mul] using! (h.tiny k).cd_loc.loc_bilin
    ((loc_valid _).bound_const ha) (ContinuousLinearMap.lsmul ℝ ℝ) hp

theorem cut_loc (ha : hLoc s a r) (hr : r < R) :
    Ev (hLoc s (trim far a) R) := by
  have hb : Ev (∀ i, torGauge (sob s) (spot i (trim far a)) R) := by
    refine ev_forall.mpr fun i => ?_
    obtain ⟨t, ht⟩ := freeze (shift i)
    obtain ⟨e, he⟩ := ht.thaw n
    have hb := ht.pay (loc_valid _) ha (he.mul_loc ⟨_, ha⟩) hr
    filter_upwards [hb, (he.overlay a).spot] with _ hb hc
    rw [hc]
    exact hb.bound i
  filter_upwards [hb] with _ hb
  exact ⟨by rw [trim, Pi.smul_apply', ha.at_zero, smul_zero], hb⟩

theorem cut_twoG (hN : 0 < N) (ha : twoG N s q a r) (hr : r < R) :
    Ev (twoG N s q (trim far a) R) := by
  simp only [twoG_ball hN] at ha ⊢
  exact (cut_loc ha.1 hr).and (cut_loc ha.2 (mul_lt_mul_of_pos_left hr (by positivity)))

theorem cut_wG {β : ℝ} {w : Tensor} (hN : 0 < N) (hw : wG N β k w r) (hr : r < R) :
    Ev (wG N β k (trim far w) R) := by
  simp only [wG_ball hN] at hw ⊢
  refine (cut_scC hN hw.1 hr).and ((cut_twoG hN hw.2.1 ?_).and (cut_twoG hN hw.2.2 ?_))
    <;> exact mul_lt_mul_of_pos_left hr (by positivity)

end

/-! ## Dyadic slots

The slot costs are again local (this time the tests include
time slices). We combine freezing with finite band propagation for
the Littlewood-Paley clips. Allow even a transition between
backgrounds, assuming bounds and compatibility for the reduced linear
differential operators.
-/

section
open Micro

variable [DilationAPI]

theorem clip_gauge {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [hR : GRel R b]
    {u : Hy Tensor} {A : Hy ℝ} (hu : GBound R (cdGauge j) u A)
    (B : ℝ) (i k : ℕ) : GBound R (cdGauge k) (clip B i u) A := by
  rw [clip]
  split
  · obtain ⟨r, hu, ha⟩ := hu
    have hi : 1 ≤ dyFreq i := one_le_pow₀ (by norm_num)
    have h := Dub.loc_band (b := b) (.of_forall hi) (GBound.of_ball hu).cd_loc (k+3)
    exact (h.loc_cd (by linarith)).trans_rel
      (GRel.pre (b.of_bound (.const_mul _ .rfl)) ha)
  · exact (cdGauge_evValid k).zero

theorem clip_mem {u : Tensor} (hu : (cdGauge j).mem u) (B : ℝ) (i k : ℕ) :
    (cdGauge k).mem (clip B i u) :=
  ev_const.mp (clip_gauge ((cdGauge_valid _).bound_const hu) B i k).mem

end

theorem spots_congr {u v : Tensor} {z : V 4} (hz : z ≠ 0)
    (h : ∀ y, y ≠ 0 → |ell y - ell z| ≤ beltWidth + beltWidth → u y = v y)
    (Q : ℤ → Tensor → Tensor) :
    putSpots (fun j => Q j (spot j u)) z = putSpots (fun j => Q j (spot j v)) z := by
  rw [putSpots_finsum, putSpots_finsum]
  refine finsum_congr fun j => ?_
  by_cases ho : spotOut (dy (-j) z) = 0
  · rw [putSpot, patch_apply, patch_apply, ho, zero_smul, zero_smul]
  have he : spot j u = spot j v := by
    refine look_congr _ fun y hy => ?_
    have hy := support_spotIn hy
    have ho := in_spot (support_spotOut ho)
    rw [ell_dy hz, shift_neg, ← sub_eq_add_neg] at ho
    refine h _ ((dy_eq_zero _).not.mpr hy.1) ?_
    rw [ell_dy hy.1, ← sub_sub_eq_add_sub]
    exact (abs_sub _ _).trans (add_le_add (in_spot hy) ho)
  rw [he]

theorem clip_congr {u v : Tensor} {z : V 4} (hz : z ≠ 0)
    (h : ∀ y, y ≠ 0 → |ell y - ell z| ≤ beltWidth + beltWidth → u y = v y)
    (B : ℝ) (i : ℕ) : clip B i u z = clip B i v z := by
  rw [clip]
  split
  · rw [cLP_def, cLP_def]
    exact spots_congr hz h _
  · rfl

theorem Overlay.clip {a b : Hy Tensor} (h : Overlay w a b) (B : ℝ) (i : ℕ) :
    Overlay w (clip B i a) (clip B i b) := by
  intro A
  filter_upwards [h (beltWidth + beltWidth + A)] with _ h z hz ha
  exact clip_congr hz (fun _ hy hh =>
    h _ hy ((abs_sub_le ..).trans (add_le_add hh ha))) _ _

section

open Micro

variable {i : Hy ℤ} {u v : Tensor}

private theorem fade_spot (hi : Near atTop (shift i)) (hu : Fade0 u) (hr : 0 < r) :
    Ev (∀ x, ‖spot i u x‖ ≤ r) := by
  obtain ⟨C, hC⟩ := isCompact_spotBand.exists_bound_of_continuousOn
    (mask_spotIn (n := 4)).smooth.continuous.continuousOn
  have hp : 0 < max 1 C := one_pos.trans_le (le_max_left ..)
  refine ev_forall.mpr fun x => ?_
  by_cases hx : Ev (spotIn (wrap x) = 0)
  · filter_upwards [hx] with _ h
    rw [spot, look_apply, h, zero_smul, norm_zero]
    exact hr.le
  have hx := (ev_not.mpr hx).mono fun h => support_spotIn h
  have hy : Near Right (dy i (wrap x)) := by
    apply right_of_ell
    refine near_atTop.mpr fun A => ?_
    filter_upwards [hx, near_atTop.mp hi (A - shift (-6))] with _ hx hi
    rw [ell_dy hx.1]
    exact (sub_le_iff_le_add'.mp hi).trans (add_le_add hx.2.1 le_rfl)
  have hy := (hy.map hu).ev (Metric.ball_mem_nhds 0 (div_pos hr hp))
  filter_upwards [hx, hy] with _ hx hy
  rw [spot, look_apply, norm_smul]
  rw [dist_zero_right] at hy
  exact (mul_le_mul_of_nonneg_right ((hC _ hx).trans (le_max_right ..)) (norm_nonneg _)).trans
    ((le_div_iff₀' hp).mp hy.le)

/-- Near the center of the spot: pay for the new field in terms of the
old. Either we are far out the end so the fields are close, or the
frozen scalar vanishes. -/
private theorem Freeze.slice (ht : Freeze (shift i) t)
    (hu : sliceG u r) (hv : (cdGauge 0).mem v) (h : Fade0 (v - u)) (hr : r < R) :
    Ev (∀ a, torGauge (n := 3) 1 (t • fun x => spot i v (tx a x)) R) := by
  have hp := (sliceG_valid.nonneg hu).trans hr.le
  by_cases hi : Near atTop (shift i)
  · filter_upwards [ht.abs_le, fade_spot hi h (sub_pos.mpr hr)] with _ ht h a
    let p (x : V 3) := spot i u (tx a x)
    let q (x : V 3) := spot i v (tx a x)
    have hb := sliceG_ball.mp hu i a
    have hc : Continuous q :=
      (hv.choose_spec.isCd.contDiff_spot (by simp) i).continuous.comp
        ((txCLE _).continuous.comp (continuous_const.prodMk continuous_id))
    rw [map_sub] at h
    have hd : torGauge 1 (q - p) (R-r) :=
      torBall_of_bound ((slicePer (tPer_spot _ _) _).sub hb.per)
        (hc.sub hb.continuous) (fun _ => h _)
    have he : torGauge 1 q R := by
      simpa only [sub_add_cancel] using (torGauge_valid _).add hd (show torGauge 1 p r from hb)
    exact (torGauge_valid _).mono ((torGauge_valid _).smul _ he) (mul_le_of_le_one_left hp ht)
  · filter_upwards [ht.left hi] with _ ht _
    rw [ht, zero_smul]
    exact (torGauge_valid _).zero_of_nonneg hp

/-- Slice bounds for an input that on each spot looks like the frozen
scalar times a field comparable at that end, plus a small error. -/
theorem cut_slice {a : Hy Tensor}
    (hu : sliceG u r) (hv : (cdGauge 0).mem v) (h : Fade0 (v - u)) (hr : r < R)
    (ha : ∀ w t : Hy ℝ, Freeze w t →
      ∃ e : Hy Tensor, e ≺₀g[cdGauge 0] 1 ∧ Overlay w a (t • v + e)) :
    Ev (sliceG a R) := by
  obtain ⟨s, hrs, hs⟩ := exists_between hr
  simp only [sliceG_ball]
  refine ev_forall.mpr fun i => ?_
  obtain ⟨t, ht⟩ := freeze (shift i)
  obtain ⟨e, he, ha⟩ := ha _ _ ht
  have he := sliceG_valid.evValid.little_one.mp (Dub.slice_cd he) _ (sub_pos.mpr hs)
  filter_upwards [ha.spot, he, ht.slice hu hv h hrs] with _ ha he hb x
  rw [ha, map_add, map_smul]
  exact (torGauge_valid _).mono
    ((torGauge_valid _).add (hb x) (sliceG_ball.mp he i x)) (add_sub_cancel ..).le

end

/-- Compatibility hypotheses for moving slots to a core `d` from `s`.
Weak qualitative compatibility at the matching end suffices. -/
structure Crossover (d s : Core) : Prop where
  cost : ∃ C, ∀ (u : Tensor) r, cdGauge 4 u r → cdGauge 0 (lhs d u) (C*r)
  fade (u : Tensor) : (cdGauge 4).mem u → Fade0 (lhs d u - lhs s u)

theorem Overlay.lhs {a b : Hy Tensor} (h : Overlay w a b) (d : Core) :
    Overlay w (lhs d a) (lhs d b) := by
  intro A
  filter_upwards [h (A+1)] with _ h x hx hA
  rw [lhs_apply, lhs_apply, jPhys_congr]
  have hh : ContinuousAt (fun x => |ell x - w|) x :=
    ((contDiffAt_ell (m := 0) hx).continuousAt.sub continuousAt_const).abs
  exact ((hh.eventually (gt_mem_nhds (hA.trans_lt (lt_add_one _)))).and
    (eventually_ne_nhds hx)).mono fun _ hy => h _ hy.2 hy.1.le

namespace Crossover

variable {s : Core} (hc : Crossover d s)
include hc

theorem refl : Crossover d d :=
  ⟨hc.cost, fun _ _ => by rw [sub_self]; exact .zero⟩

theorem cut_slot {u : Tensor} {a : Hy Tensor} {q : ℝ} (hq : 0 < q)
    (hu : (cdGauge 4).mem u) (hs : slotG s q u r) (hr : r < R)
    (hov : ∀ w t : Hy ℝ, Freeze w t →
      ∃ e : Hy Tensor, e ≺₀g[cdGauge 4] 1 ∧ Overlay w a (t • u + e)) :
    Ev (slotG d q a R) := by
  obtain ⟨C, hC⟩ := hc.cost
  have hm : (cdGauge 0).mem (lhs d u) := ⟨_, hC _ _ hu.choose_spec⟩
  rw [slotG_ball hq] at hs
  simp only [slotG_ball hq]
  refine (cut_slice hs.1 (lower_cd hu (by decide)) (by rw [sub_self]; exact .zero)
    (mul_lt_mul_of_pos_left hr (by positivity)) ?_).and
    (cut_slice hs.2 hm (hc.fade _ hu) (mul_lt_mul_of_pos_left hr (by positivity)) ?_)
  · intro w t ht
    obtain ⟨e, he, hov⟩ := hov _ _ ht
    exact ⟨e, he.map (.of_forall fun _ h => CdBall.lower h (by decide)), hov⟩
  · intro w t ht
    obtain ⟨e, he, hov⟩ := hov _ _ ht
    refine ⟨lhs d e, he.map_const_factor _ (.of_forall (hC _)), ?_⟩
    simpa only [lhs_add, lhs_smul] using hov.lhs d

theorem cut_slots [DilationAPI] {u : Tensor} {B : ℝ} (hu : (cdGauge j).mem u)
    (hs : slotsG N s (fun i => clip B i u) r) (hr : r < R) :
    Ev (slotsG N d (fun i => clip B i (trim far u)) R) := by
  rw [slotsG_ball] at hs
  simp only [slotsG_ball]
  refine (eventually_all_finset _).mpr fun i hi =>
    hc.cut_slot (dyFreq_pos _) (clip_mem hu B i 4) (hs i hi) hr
      (fun w t ht => ?_)
  obtain ⟨μ, hm⟩ := ht.thaw 4
  refine ⟨_, clip_gauge (mask_cd (hm.tiny _) hu) B i 4, ?_⟩
  simpa only [map_add, map_smul] using (hm.overlay u).clip B i

end Crossover

variable {s : Core} {β : ℝ}

open Micro in
theorem cut_vG [DilationAPI] [TorBoxAPI]
    {u : Tensor} (hN : 0 < N) (hc : Crossover d s) (hu : vG N β s k u r) (hr : r < R) :
    Ev (vG N β d k (trim far u) R) := by
  rw [vG_ball hN] at hu
  simp only [vG_ball hN]
  have hm : (cdGauge 0).mem u := ⟨_, (scC_ball hN).mp hu.1 _ (Nat.zero_le _)⟩
  exact (cut_scC hN hu.1 hr).and ((hc.cut_slots hm hu.2.1 hr).and
    (cut_twoG hN hu.2.2 (mul_lt_mul_of_pos_left hr (by positivity))))

def trimY (m : ℕ) (y : Y) : Y :=
  (trim m y.v, trim m y.w, trim m y.c, trim m y.a, trim m y.H)

/-- Trimming and changing backgrounds, keeping as much of all the
norm bounds as desired. -/
theorem cut_yG [DilationAPI] [Micro.TorBoxAPI] {C : Calendar} {y : Y}
    (hN : 0 < N) (hc : Crossover d s) (hy : yG N C β s k y r) (hr : r < R) :
    Ev (yG N C β d k (trimY far y) R) := by
  rw [yG_ball] at hy
  simp only [yG_ball]
  have hcap (m : ℕ) : Cap C.α (trim m y.c) := by
    intro x hx
    rw [trim, Pi.smul_apply', hy.2.2.1.1 x hx, smul_zero]
  exact (cut_vG hN hc hy.1 hr).and ((cut_wG hN hy.2.1 hr).and
    (((Ev.of_forall (hcap far)).and (cut_twoG hN hy.2.2.1.2 hr)).and
      ((cut_cd hy.2.2.2.1 hr).and (cut_phase hy.2.2.2.2 hr))))

end

/-!
# Differential operators and matching

* Comparisons near the matching end, needing no safety hypothesis
  away from that end for the comparison field.
* A class `Conic` for homogeneous operators Lipschitz in jets; stable
  under weight conjugation; small commutator with trimming.
* Applicability to gravitational expressions.
-/

open Render.Gravity

local notation "T" => V 4
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {i j k : ℕ}

/-! ## Matching -/

variable {x : T} {u v : T → E} {r : ℝ}

theorem here_cd (hx : x ≠ 0) (hu : cdGauge k u r) : here k x u r :=
  (Source.field k).drop hx hu

theorem here_mem (hx : x ≠ 0) (hu : (cdGauge k).mem u) : (here k x).mem u :=
  hu.imp fun _ => here_cd hx

theorem here_lower (hu : here k x u r) (hle : j ≤ k) : here j x u r :=
  ⟨hu.1.of_le (by exact_mod_cast hle), (cnorm_mono hle).trans hu.2⟩

section

variable {A B : Type} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
variable {s : Source A} {t : Source B} {a a' : A} {b b' : B}

/-- The first argument bounded, the second matching down the right end. -/
structure Twin (s : Source A) (a a' : A) : Prop where
  mem : s.space.mem a
  tail (ε : ℝ) : 0 < ε → ∀ᶠ x in Right, s.loc x (a - a') ε

def Safe (s : Source A) (a : A) : Prop :=
  ∃ N, ∀ x, x ≠ 0 → s.safe x N a

theorem Safe.field (k : ℕ) (u : T → E) : Safe (.field k) u := ⟨0, fun _ _ => trivial⟩

theorem Safe.pair (ha : Safe s a) (t : Source B) (b : B) :
    Safe (s.withRight t) (a, b) := ha

abbrev Twins (k : ℕ) (u v : T → E) := Twin (.field k) u v

theorem Twin.refl (ha : s.space.mem a) : Twin s a a :=
  ⟨ha, by simpa only [sub_self] using fun _ he =>
    punctured_right.mono fun _ hx => (s.locValid hx).zero_of_nonneg he.le⟩

theorem Twin.pair (ha : Twin s a a') (hb : Twin t b b') :
    Twin (s.withRight t) (a, b) (a', b') := by
  obtain ⟨r, hr⟩ := ha.mem
  obtain ⟨r', hr'⟩ := hb.mem
  exact ⟨⟨_, s.valid.mono hr (le_max_left r r'), t.valid.mono hr' (le_max_right ..)⟩,
    fun ε he => (ha.tail ε he).and (hb.tail ε he)⟩

theorem Twin.add {p p' : A} (ha : Twin s a a') (hp : Twin s p p') :
    Twin s (a+p) (a'+p') := by
  refine ⟨s.valid.add_mem ha.mem hp.mem, fun ε he => ?_⟩
  filter_upwards [punctured_right, ha.tail _ (half_pos he), hp.tail _ (half_pos he)]
    with x hx ha hp
  simpa only [add_halves, sub_add_sub_comm] using (s.locValid hx).add ha hp

theorem Twin.sub {p p' : A} (ha : Twin s a a') (hp : Twin s p p') :
    Twin s (a-p) (a'-p') := by
  refine ⟨s.valid.sub_mem ha.mem hp.mem, fun ε he => ?_⟩
  filter_upwards [punctured_right, ha.tail _ (half_pos he), hp.tail _ (half_pos he)]
    with x hx ha hp
  simpa only [add_halves, sub_sub_sub_comm] using (s.locValid hx).sub ha hp

theorem controls_mem {f : A → T → E} (hf : Controls s k f)
    (ha : s.space.mem a) (hs : Safe s a) :
    (cdGauge k).mem (f a) := by
  obtain ⟨M, ha⟩ := ha
  obtain ⟨N, hs⟩ := hs
  obtain ⟨_, -, h⟩ := hf.bound M N
  exact ⟨_, h ha hs⟩

/-- Preservation of jet matching by a locally Lipschitz operator.
For metric sources we will only assume nondegeneracy bounds on the
first metric. Stability recovers them down the right end for the other. -/
theorem Twin.map (ha : Twin s a a') {f : A → T → E} (hf : Controls s k f)
    (hs : Safe s a) : Twins k (f a) (f a') := by
  refine ⟨controls_mem hf ha.mem hs, fun ε he => ?_⟩
  obtain ⟨M, hm⟩ := ha.mem
  obtain ⟨N, hs⟩ := hs
  obtain ⟨δ, hd, N', hN⟩ := s.stable M N
  obtain ⟨C, hp, hl⟩ := hf.lip (M+δ) N'
  filter_upwards [punctured_right, ha.tail δ hd, ha.tail _ (div_pos he hp)] with x hx hb hc
  have hv := s.locValid hx
  have hm := s.drop hx hm
  have hs' : s.safe x N' a :=
    hN hx hm (hs x hx) (by rw [sub_self]; exact hv.zero_of_nonneg hd.le)
  have hs'' : s.safe x N' a' :=
    hN hx hm (hs x hx) (by simpa only [neg_sub] using hv.neg hb)
  have hm' : s.loc x a' (M+δ) := by simpa only [sub_sub_cancel] using hv.sub hm hb
  simpa only [mul_div_cancel₀ _ hp.ne'] using!
    hl hx (hv.mono hm (le_add_of_nonneg_right hd.le)) hs' hm' hs'' hc

end

theorem twins_refl (hu : (cdGauge k).mem u) : Twins k u u := Twin.refl hu

theorem twins [FiniteDimensional ℝ E]
    (hu : (cdGauge k).mem u) (hv : (cdGauge k).mem v) (h : Fade0 (u - v)) (hle : j < k) :
    Twins j u v := by
  have hm := (cdGauge_valid k).sub_mem hu hv
  refine ⟨lower_cd hu hle.le, fun ε he => ?_⟩
  filter_upwards [punctured_right, h.tail hm hle he] with x hx hb
  exact ⟨(here_mem hx (lower_cd hm hle.le)).choose_spec.1, hb⟩

theorem Twin.lower (hu : Twins k u v) (hle : j ≤ k) : Twins j u v :=
  ⟨lower_cd hu.mem hle, fun ε he => (hu.tail ε he).mono fun _ h => here_lower h hle⟩

theorem Twin.fade (hu : Twins k u v) : Fade0 (u - v) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [hu.tail _ (half_pos he)] with x hx
  rw [dist_zero_right]
  exact ((norm_le_cnorm k _ _).trans hx.2).trans_lt (half_lt_self he)

/-- Nondegeneracy everywhere (off the origin), with uniform bounds
on the reciprocal determinant. -/
abbrev Secure (g : Tensor) := Safe (.metric 0) g

theorem Twin.metric {g g' : Tensor} (h : Twins k g g') : Twin (.metric k) g g' :=
  ⟨h.mem, h.tail⟩

theorem Secure.at_level {g : Tensor} (hs : Secure g) (k : ℕ) : Safe (.metric k) g := hs

namespace Twin
variable {g g' h h' : Tensor} {b b' : BlockField} {a a' : VField}

protected theorem grav (hg : Twins (k+2) g g') (hs : Secure g) :
    Twins k (grav g) (grav g') :=
  hg.metric.map (grav_controls k) hs

protected theorem gravLin (hg : Twins (k+2) g g') (hs : Secure g)
    (hh : Twins (k+2) h h') : Twins k (gravLin g h) (gravLin g' h') :=
  (hg.metric.pair hh).map (gravLin_controls k) ((hs.at_level _).pair _ _)

protected theorem gaugeZ (hb : Twins k b b') (ha : Twins (k+1) a a') :
    Twins k (gaugeZ b a) (gaugeZ b' a') :=
  (hb.pair ha).map (gaugeZ_controls k) ((Safe.field _ _).pair _ _)

protected theorem gaugeC (hb : Twins (k+1) b b') (hh : Twins (k+1) h h') :
    Twins k (gaugeC b h) (gaugeC b' h') :=
  (hb.pair hh).map (gaugeC_controls k) ((Safe.field _ _).pair _ _)

end Twin

/-! ## Homogeneous differential operators -/

/-- Lipschitz in jet norms, uniformly across the cylinder. -/
structure Conic (i j : ℕ) (D : (T → E) → T → F) : Prop where
  at_zero (u : T → E) : D u 0 = 0
  smul (t : ℝ) (u : T → E) : D (t • u) = t • D u
  lip : ∃ C > 0, ∀ ⦃x u v r⦄, x ≠ 0 → (here i x).mem u → (here i x).mem v →
    here i x (u - v) r → here j x (D u - D v) (C*r)

theorem cd_of_here (hu : u 0 = 0) (hr : 0 ≤ r) (h : ∀ x, x ≠ 0 → here k x u r) :
    cdGauge k u r := ⟨⟨hu, fun hx => (h _ hx).1⟩, hr, fun hx => (h _ hx).2⟩

namespace Conic

variable {D D' : (T → E) → T → F} (hD : Conic i j D)
include hD

theorem zero : D 0 = 0 := by simpa only [zero_smul] using hD.smul 0 0

theorem cost_sub : ∃ C > 0, ∀ ⦃u v r⦄, (cdGauge i).mem u → (cdGauge i).mem v →
    cdGauge i (u - v) r → cdGauge j (D u - D v) (C*r) := by
  obtain ⟨C, hp, h⟩ := hD.lip
  refine ⟨C, hp, fun u v r hu hv hr => cd_of_here ?_ (mul_nonneg hp.le hr.nonneg)
    (fun _ hx => h hx (here_mem hx hu) (here_mem hx hv) (here_cd hx hr))⟩
  rw [Pi.sub_apply, hD.at_zero, hD.at_zero, sub_self]

theorem cost : ∃ C > 0, ∀ ⦃u r⦄, cdGauge i u r → cdGauge j (D u) (C*r) := by
  obtain ⟨C, hp, h⟩ := hD.cost_sub
  refine ⟨C, hp, fun u r hr => ?_⟩
  simpa only [hD.zero, sub_zero] using h ⟨_, hr⟩ (cdGauge_valid i).zero_mem
    (by rwa [sub_zero])

theorem mem (hu : (cdGauge i).mem u) : (cdGauge j).mem (D u) :=
  ⟨_, hD.cost.choose_spec.2 hu.choose_spec⟩

theorem loc_mem (hx : x ≠ 0) (hu : (here i x).mem u) : (here j x).mem (D u) := by
  obtain ⟨C, -, h⟩ := hD.lip
  have h := h hx hu (here_valid i hx).zero_mem (by rw [sub_zero]; exact hu.choose_spec)
  rw [hD.zero, sub_zero] at h
  exact ⟨_, h⟩

protected theorem comp {D'' : (T → G) → T → E} (hD' : Conic k i D'') :
    Conic k j (fun u => D (D'' u)) where
  at_zero _ := hD.at_zero _
  smul _ _ := by rw [hD'.smul, hD.smul]
  lip := by
    obtain ⟨C, hp, h⟩ := hD.lip
    obtain ⟨C', hp', h'⟩ := hD'.lip
    refine ⟨C*C', mul_pos hp hp', fun x u v r hx hu hv hr => ?_⟩
    rw [mul_assoc]
    exact h hx (hD'.loc_mem hx hu) (hD'.loc_mem hx hv) (h' hx hu hv hr)

theorem add (h' : Conic i j D') : Conic i j (fun u => D u + D' u) where
  at_zero _ := by rw [Pi.add_apply, hD.at_zero, h'.at_zero, add_zero]
  smul _ _ := by rw [hD.smul, h'.smul, smul_add]
  lip := by
    obtain ⟨C, hp, h⟩ := hD.lip
    obtain ⟨C', hp', h'⟩ := h'.lip
    refine ⟨C+C', add_pos hp hp', fun x u v r hx hu hv hr => ?_⟩
    rw [add_mul, add_sub_add_comm]
    exact (here_valid j hx).add (h hx hu hv hr) (h' hx hu hv hr)

theorem sub (h' : Conic i j D') : Conic i j (fun u => D u - D' u) where
  at_zero _ := by rw [Pi.sub_apply, hD.at_zero, h'.at_zero, sub_zero]
  smul _ _ := by rw [hD.smul, h'.smul, smul_sub]
  lip := by
    obtain ⟨C, hp, h⟩ := hD.lip
    obtain ⟨C', hp', h'⟩ := h'.lip
    refine ⟨C+C', add_pos hp hp', fun x u v r hx hu hv hr => ?_⟩
    rw [add_mul, sub_sub_sub_comm]
    exact (here_valid j hx).sub (h hx hu hv hr) (h' hx hu hv hr)

theorem order (hle : i ≤ k) : Conic k j D where
  at_zero := hD.at_zero
  smul := hD.smul
  lip := by
    obtain ⟨C, hp, h⟩ := hD.lip
    exact ⟨C, hp, fun _ _ _ _ hx hu hv hr => h hx ⟨_, here_lower hu.choose_spec hle⟩
      ⟨_, here_lower hv.choose_spec hle⟩ (here_lower hr hle)⟩

theorem fade [FiniteDimensional ℝ E] (hu : (cdGauge k).mem u)
    (hf : Fade0 u) (hle : i < k) : Fade0 (D u) := by
  obtain ⟨C, hp, h⟩ := hD.lip
  have hm := lower_cd hu hle.le
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have ht := twins hu (cdGauge_valid k).zero_mem (by rwa [sub_zero]) hle
  filter_upwards [punctured_right, ht.tail _ (div_pos (half_pos he) hp)] with x hx hr
  have h := h hx (here_mem hx hm) (here_valid i hx).zero_mem hr
  rw [hD.zero, sub_zero, mul_div_cancel₀ _ hp.ne'] at h
  rw [dist_zero_right]
  exact ((norm_le_cnorm j _ _).trans h.2).trans_lt (half_lt_self he)

end Conic

theorem here_congr (hu : here k x u r) (h : u =ᶠ[𝓝 x] v) : here k x v r :=
  ⟨hu.1.congr_of_eventuallyEq h.symm, (cnorm_congr h.symm).le.trans hu.2⟩

theorem Freeze.jet {x : Hy T} {t : Hy ℝ} (h : Freeze (ell x) t)
    (hx : Ev (x ≠ 0)) (hu : (cdGauge k).mem u) (hr : 0 < r) :
    Ev (here k x (trim far u - t • u) r) := by
  obtain ⟨e, he⟩ := h.thaw 4
  have hb := (cdGauge_evValid k).little_one.mp (mask_cd (he.tiny k) hu) r hr
  filter_upwards [hx, hb, he.germ hx u] with _ hx hb hc
  refine here_congr (here_cd hx hb) ?_
  simpa only [add_sub_cancel_left] using hc.symm.sub (EventuallyEq.refl _ (t • u))

theorem Conic.comm {D : (T → E) → T → F} (hD : Conic i j D)
    (hu : (cdGauge i).mem u) :
    D (trim far u) - trim far (D u) ≺₀g[cdGauge j] 1 := by
  obtain ⟨C, hp, h⟩ := hD.lip
  refine (cdGauge_evValid j).little_one.mpr fun r hr => ?_
  have hb : Ev (∀ x, x ≠ 0 → here j x (D (trim far u) - trim far (D u)) r) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    obtain ⟨t, ht⟩ := freeze (ell x)
    have h₁ := ht.jet hx hu (div_pos (half_pos hr) hp)
    have h₂ := ht.jet hx (hD.mem hu) (half_pos hr)
    filter_upwards [hx, h₁, h₂, (aft_cd hu).mem] with _ hx h₁ h₂ ha
    have h₁ := h hx (here_mem hx ha)
      ((here_valid i hx).smul_mem _ (here_mem hx hu)) h₁
    rw [hD.smul, mul_div_cancel₀ _ hp.ne'] at h₁
    simpa only [sub_sub_sub_cancel_right, add_halves] using (here_valid j hx).sub h₁ h₂
  filter_upwards [hb] with _ hb
  refine cd_of_here ?_ hr.le hb
  rw [Pi.sub_apply, hD.at_zero, trim, Pi.smul_apply', hD.at_zero, smul_zero, sub_zero]

theorem here_mul (hx : x ≠ 0) {μ : T → ℝ} {q : ℝ}
    (hm : here k x μ q) (hu : here k x u r) :
    here k x (μ • u) (2^k * q * r) := by
  refine ⟨hm.1.smul hu.1, ?_⟩
  let L (y : T) := rad x • y
  have hd : L (dir x) = x := rad_smul_dir _
  have hL : ContDiffAt ℝ k L (dir x) := contDiffAt_id.const_smul (rad x)
  have h₁ : ContDiffAt ℝ k μ (L (dir x)) := hd.symm ▸ hm.1
  have h₂ : ContDiffAt ℝ k u (L (dir x)) := hd.symm ▸ hu.1
  have hq := (here_valid k hx).nonneg hm
  refine (jnorm_smul (h₁.comp _ hL) (h₂.comp _ hL)).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left hm.2 (by positivity)) hu.2
    (jnorm_nonneg ..) (by positivity)

variable {Ω : Weight}

theorem here_weight (h : Ω.Proper) (k : ℕ) : ∃ C > 0, ∀ ⦃x⦄, x ≠ 0 →
    here k x Ω.val (C * Ω x) ∧ here k x Ω.val⁻¹ (C * (Ω x)⁻¹) := by
  obtain ⟨C, hc⟩ := h.control k
  refine ⟨C, one_pos.trans_le hc.one_le, fun x hx => ?_⟩
  have hs := (h.smooth_val hx).of_le
    ((WithTop.coe_natCast k).ge.trans (WithTop.coe_le_coe.mpr le_top))
  exact ⟨⟨hs, hc.cnorm_val hx⟩, hs.inv (Ω.pos _).ne', hc.cnorm_inv hx⟩

/-- Weight conjugation preserves the Lipschitz condition. -/
theorem Conic.conjugate {D : (T → E) → T → F} (hD : Conic i j D)
    (h : Ω.Proper) : Conic i j (fun u => Ω.val⁻¹ • D (Ω.val • u)) where
  at_zero _ := by rw [Pi.smul_apply', hD.at_zero, smul_zero]
  smul t u := by
    rw [smul_comm _ t u, hD.smul, smul_comm _ t]
  lip := by
    obtain ⟨A, hA, h₁⟩ := here_weight h i
    obtain ⟨B, hB, h₂⟩ := here_weight h j
    obtain ⟨C, hC, h₃⟩ := hD.lip
    refine ⟨2^i * 2^j * A * B * C, by positivity, fun x u v r hx hu hv hr => ?_⟩
    have ha := (h₁ hx).1
    have hd := here_mul hx ha hr
    rw [smul_sub] at hd
    have he := h₃ hx ⟨_, here_mul hx ha hu.choose_spec⟩
      ⟨_, here_mul hx ha hv.choose_spec⟩ hd
    have he := here_mul hx (h₂ hx).2 he
    have hp := Ω.pos x
    rw [← smul_sub]
    refine (here_valid j hx).mono he (le_of_eq ?_)
    field_simp

theorem weight_mem (h : Ω.Proper) (hΩ : ∀ x, Ω x ≤ 1)
    (hu : (cdGauge k).mem u) : (cdGauge k).mem (Ω.val • u) := by
  obtain ⟨r, hu⟩ := hu
  have hr := hu.nonneg
  obtain ⟨C, hp, hc⟩ := here_weight h k
  refine ⟨2^k * C * r, cd_of_here ?_ (by positivity) (fun x hx => ?_)⟩
  · rw [Pi.smul_apply', hu.isCd.at_zero, smul_zero]
  · exact here_mul hx ((here_valid k hx).mono (hc hx).1
      (mul_le_of_le_one_right hp.le (hΩ x))) (here_cd hx hu)

/-! ## Gravitational operators -/

/-- Pass to a uniform Lipschitz bound in the last argument despite a
local bound in the controls, using homogeneity. -/
theorem conic_of_controls {A : Type} [AddCommGroup A] [Module ℝ A]
    {s : Source A} {f : A × (T → E) → T → F}
    (hf : Controls (s.withRight (.field i)) j f)
    {a : A} (ha : s.space.mem a) (hs : Safe s a)
    (hz : ∀ u, f (a, u) 0 = 0) (hm : ∀ (t : ℝ) u, f (a, t • u) = t • f (a, u)) :
    Conic i j (fun u => f (a, u)) where
  at_zero := hz
  smul := hm
  lip := by
    obtain ⟨M, ha⟩ := ha
    obtain ⟨N, hs⟩ := hs
    obtain ⟨C, hp, h⟩ := hf.lip (max M 1) N
    refine ⟨C, hp, fun x u v r hx hu hv hr => ?_⟩
    obtain ⟨p, hu⟩ := hu
    obtain ⟨q, hv⟩ := hv
    have hw := here_valid (E := E) i hx
    obtain ⟨t, ht⟩ := exists_gt (max p q)
    obtain ⟨htu, htv⟩ := max_lt_iff.mp ht
    have ht := (hw.nonneg hu).trans_lt htu
    have scale {w : T → E} {r} (h : here i x w r) : here i x (t⁻¹ • w) (t⁻¹*r) := by
      simpa only [abs_of_pos (inv_pos.mpr ht)] using hw.smul t⁻¹ h
    have ht' {w : T → E} {r} (h : here i x w r) (hw' : r < t) :
        here i x (t⁻¹ • w) (max M 1) :=
      hw.mono (scale h) (((inv_mul_le_iff₀ ht).mpr (by simpa using hw'.le)).trans
        (le_max_right ..))
    have ha := (s.locValid hx).mono (s.drop hx ha) (le_max_left M 1)
    have hd := scale hr
    rw [smul_sub] at hd
    have hz : s.loc x (a-a) (t⁻¹*r) := by
      rw [sub_self]
      exact (s.locValid hx).zero_of_nonneg (hw.nonneg hd)
    have hl := h (a := (a, _)) (a' := (a, _)) hx ⟨ha, ht' hu htu⟩ (hs x hx)
      ⟨ha, ht' hv htv⟩ (hs x hx) ⟨hz, hd⟩
    rw [hm, hm, ← smul_sub, mul_left_comm C] at hl
    simpa only [smul_smul, mul_inv_cancel₀ ht.ne', one_smul, abs_of_pos ht,
      mul_inv_cancel_left₀ ht.ne'] using (here_valid j hx).smul t hl

variable {g : Tensor} {b : BlockField}

theorem gravLin_conic (hg : (cdGauge (k+2)).mem g) (hs : Secure g) :
    Conic (k+2) k (gravLin g) :=
  conic_of_controls (gravLin_controls k) hg hs (gravLin_at_zero _) (gravLin_linear _).smul

theorem gravPrin_conic (hg : (cdGauge k).mem g) (hs : Secure g) :
    Conic (k+2) k (gravPrin g) :=
  conic_of_controls (gravPrin_controls k) hg hs (gravPrin_at_zero _) (gravPrin_linear _).smul

theorem gaugeC_conic (hb : (cdGauge (k+1)).mem b) : Conic (k+1) k (gaugeC b) :=
  conic_of_controls (gaugeC_controls k) hb (.field _ _)
    (gaugeC_at_zero _) (gaugeC_linear _).smul

theorem gaugeZ_conic (hb : (cdGauge k).mem b) : Conic (k+1) k (gaugeZ b) :=
  conic_of_controls (gaugeZ_controls k) hb (.field _ _)
    (gaugeZ_at_zero _) (gaugeZ_linear _).smul

open scoped _root_.Matrix

def drift (g w : Tensor) : Tensor :=
  puncture fun z => ∑ i, einB (rj1 g z) i *ᵥ (rj1 w z).2 i

theorem drift_controls (k : ℕ) :
    Controls ((Source.metric (k+1)).withRight (.field (k+1))) k
      (fun a => drift a.1 a.2) := by
  exact ((Controls.metricFst (k+1) _).rj1.pair
    (Controls.fieldSnd (E := EAlg.Ten ℝ) _ _).rj1).post_metric
    (fun y => ∑ i, einB y.1 i *ᵥ y.2.2 i) (fun y => y.1.1) continuous_fst.fst
    (fun _ hd => ContDiffAt.sum fun i _ =>
      (contDiffAt_pi.mp (einB_cd contDiffAt_fst hd) i).matrix_mulVec
        (contDiffAt_pi.mp contDiffAt_snd.snd i))
    (fun _ _ _ _ h => h)

theorem drift_conic (hg : (cdGauge (k+1)).mem g) (hs : Secure g) :
    Conic (k+1) k (drift g) := by
  refine conic_of_controls (drift_controls k) hg hs (by simp [drift]) (fun t u => ?_)
  simp only [drift, rj1_linear.smul, Pi.smul_apply, Prod.smul_snd,
    Matrix.mulVec_smul, ← Finset.smul_sum]
  funext z
  by_cases hz : z = 0 <;> simp [puncture, hz]

theorem delta_conic {d : Core} {h x : Tensor}
    (hg : (cdGauge (k+1)).mem d.g) (hs : Secure d.g)
    (hh : (cdGauge k).mem (d.g + h)) (sh : Secure (d.g + h))
    (hx : (cdGauge (k+1)).mem (d.g + x)) (sx : Secure (d.g + x)) :
    Conic (k+2) k (deltaOp d h x) := by
  have he : deltaOp d h x = fun w => gravPrin (d.g+h) w - gravPrin d.g w -
      (drift (d.g+x) w - drift d.g w) := by
    funext w
    rw [deltaOp]
    congr 1
    funext z
    by_cases hz : z = 0 <;>
      simp [drift, puncture, hz, Matrix.sub_mulVec, Finset.sum_sub_distrib]
  rw [he]
  exact ((gravPrin_conic hh sh).sub (gravPrin_conic (lower_cd hg (by omega)) hs)).sub
    (((drift_conic hx sx).sub (drift_conic hg hs)).order (by omega))

variable {d s : Core} {l : ℕ}

/-- Unconjugated differential operator for metric inputs. -/
def centerOp (d : Core) (h : Tensor) :=
  gravLin d.g h + gaugeZ d.block (gaugeC d.block h)

theorem center_conic (hg : (cdGauge (k+2)).mem d.g) (hs : Secure d.g)
    (hb : (cdGauge (k+2)).mem d.block) :
    Conic (k+2) k (centerOp d) :=
  (gravLin_conic hg hs).add ((gaugeZ_conic (lower_cd hb (by omega))).comp
    (gaugeC_conic hb))

structure ClearCore (d : Core) : Prop where
  g : (cdGauge 4).mem d.g
  block : (cdGauge 4).mem d.block
  good : Cyl.Good d.g
  stress : d.stress = 0

theorem cd_two (hu : (cdGauge k).mem u) (hle : 2 ≤ k) : IsCd 2 u :=
  hu.choose_spec.isCd.of_le (by exact_mod_cast hle)

section

variable [Gravity.API] [Gravity.StressAPI]

theorem ClearCore.center (hd : ClearCore d) {h : Tensor} (hh : (cdGauge 4).mem h) :
    lhs d h = centerOp d h := by
  funext x
  by_cases hx : x = 0
  · simp [hx, lhs_origin, centerOp]
  rw [lhs_eq hx (det_ne_of_good hd.good hx)
    ((cd_two hd.block (by decide)).contDiffAt hx)
    ((cd_two hh (by decide)).contDiffAt hx), hd.stress, Pi.zero_apply,
    (StressAPI.stressJ_linear _).map_zero, Matrix.zero_mulVec, sub_zero]
  rfl

theorem crossover (hd : ClearCore d) (hs : ClearCore s) (h : Secure d.g)
    (hg : Fade0 (d.g - s.g)) (hb : Fade0 (d.block - s.block)) :
    Crossover d s where
  cost := by
    obtain ⟨C, -, h⟩ := (center_conic (k := 0) (lower_cd hd.g (by decide)) h
      (lower_cd hd.block (by decide))).cost
    refine ⟨C, fun u r hu => ?_⟩
    rw [hd.center ⟨_, hu⟩]
    exact h (CdBall.lower hu (by decide))
  fade u hu := by
    rw [hd.center hu, hs.center hu]
    have h2 : 0+2 < 4 := by decide
    have hg := twins hd.g hs.g hg h2
    have hb := twins hd.block hs.block hb h2
    have hu := twins_refl (lower_cd hu h2.le)
    exact ((hg.gravLin h hu).add
      ((hb.lower (by decide)).gaugeZ (hb.gaugeC hu))).fade

end

section

variable (hd : Calendar.Solo l d)
include hd

theorem solo_g (hle : k ≤ 3000 + l) : (cdGauge k).mem d.g :=
  lower_cd (hd.mem.imp fun _ h => h.1.1) hle

theorem solo_block (hle : k ≤ 3000 + l) : (cdGauge k).mem d.block :=
  lower_cd (hd.mem.imp fun _ h => h.2.2) hle

theorem solo_clear : ClearCore d :=
  ⟨solo_g hd (by omega), solo_block hd (by omega), hd.base.good, hd.stress⟩

theorem solo_secure : Secure d.g := by
  obtain ⟨S, hc, hs, hg⟩ := hd.g
  have hn : ∀ a ∈ S, (EAlg.mat a).det ≠ 0 :=
    fun _ ha => (Sliced.toLorentz (hs ha)).det_ne
  obtain ⟨N, hN⟩ := hc.exists_bound_of_continuousOn
    (EAlg.mat.continuous.matrix_det.continuousOn.inv₀ hn)
  refine ⟨N, fun x hx => ?_⟩
  have hp := abs_pos.mpr (hn _ (hg x hx))
  exact (inv_le_iff_one_le_mul₀ hp).mp (by simpa using hN _ (hg x hx))

theorem solo_buffer : ∃ ε > 0, ∀ h, cdGauge 0 h ε → Secure (d.g + h) := by
  obtain ⟨M, hg⟩ := solo_g hd (Nat.zero_le _)
  obtain ⟨N, hs⟩ := solo_secure hd
  obtain ⟨ε, he, K, hk⟩ := (Source.metric 0).stable M N
  refine ⟨ε, he, fun h hh => ⟨K, fun x hx => hk hx (here_cd hx hg) (hs x hx) ?_⟩⟩
  rw [add_sub_cancel_left]
  exact here_cd hx hh

end

variable {op : Op} {y z : Y}
open Render.Gas

namespace HatchOp

variable (hh : HatchOp d Ω r op)
include hh

theorem bounded (x : T) : Ω x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  let z := (max (rad x) r) • dir x
  have hz : rad z = max (rad x) r := by
    rw [rad_smul, rad_dir hx, mul_one,
      abs_of_nonneg (le_max_of_le_right hh.pos.le)]
  exact (hh.proper.monotone_val hx (hz.symm ▸ le_max_left (rad x) r)).trans_eq
    (hh.near z (hz.symm ▸ le_max_right (rad x) r))

theorem mem (hu : (cdGauge k).mem u) : (cdGauge k).mem (Ω.val • u) :=
  weight_mem hh.proper hh.bounded hu

theorem cost0 {s : ℝ} (hu : cdGauge 0 u s) : cdGauge 0 (Ω.val • u) s := by
  refine ⟨(hh.mem ⟨_, hu⟩).choose_spec.isCd, hu.nonneg, fun {x} _ => ?_⟩
  rw [cnorm_zero, Pi.smul_apply', norm_smul, Real.norm_eq_abs, abs_of_pos (Ω.pos _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hh.bounded x)).trans (CdBall.eval hu x)

theorem tail (u : T → E) : Ω.val • u =ᶠ[Right] u :=
  (rad_right.eventually (eventually_ge_atTop r)).mono fun x hx =>
    by rw [Pi.smul_apply', hh.near x hx, one_smul]

end HatchOp

/-! ## The model operator -/

/-- Plain jet regularity and zero cap component. -/
structure RegularY (k : ℕ) (y : Y) : Prop where
  v : (cdGauge k).mem y.v
  w : (cdGauge k).mem y.w
  cap : y.c = 0
  a : (cdGauge k).mem y.a
  H : (phaseGauge 1 k).mem y.H

namespace RegularY

variable (hy : RegularY k y)
include hy

theorem metric : (cdGauge k).mem y.u := (cdGauge_valid k).add_mem hy.v hy.w

theorem lower (hle : i ≤ k) : RegularY i y :=
  ⟨lower_cd hy.v hle, lower_cd hy.w hle, hy.cap, lower_cd hy.a hle,
    hy.H.imp fun _ h => PhaseBall.of_le h hle⟩

theorem seed : (srcG 1 k).mem (y.u, y.H) := by
  obtain ⟨p, hp⟩ := hy.metric
  obtain ⟨q, hq⟩ := hy.H
  exact ⟨max p q, CdBall.mono hp (le_max_left ..),
    phaseGauge_valid.mono hq (le_max_right ..)⟩

theorem ctrl : (ctrlC (gasMode 2) k).mem y.ctrl := by
  obtain ⟨p, hp⟩ := hy.seed
  obtain ⟨q, hq⟩ := hy.a
  have hp := srcG_valid.mono hp (le_max_left p q)
  have hq := CdBall.mono hq (le_max_right p q)
  rw [Y.ctrl_apply, hy.cap]
  exact ⟨_, ⟨hp.1, nofun, hp.2⟩,
    ⟨Cap.zero, (cdGauge_valid k).zero_of_nonneg hq.nonneg⟩, hq⟩

theorem sub (hz : RegularY k z) : RegularY k (y - z) :=
  ⟨(cdGauge_valid k).sub_mem hy.v hz.v, (cdGauge_valid k).sub_mem hy.w hz.w,
    by rw [map_sub, hy.cap, hz.cap, sub_zero], (cdGauge_valid k).sub_mem hy.a hz.a,
    phaseGauge_valid.sub_mem hy.H hz.H⟩

theorem cut : Ev (RegularY k (trimY far y)) := by
  filter_upwards [(aft_cd hy.v).mem, (aft_cd hy.w).mem,
    (aft_cd hy.a).mem, (aft_phase hy.H).mem] with _ hv hw ha hH
  refine ⟨hv, hw, ?_, ha, hH⟩
  change trim far y.c = 0
  rw [hy.cap, trim, smul_zero]

end RegularY

/-- Qualitative decay for inputs. -/
structure FadeY (y : Y) : Prop where
  v : Fade0 y.v
  w : Fade0 y.w
  a : Fade0 y.a
  H (p : V 3) : Fade0 (fun x => y.H x p)

theorem FadeY.metric (hy : FadeY y) : Fade0 y.u := hy.v.add hy.w

theorem trim_metric (m : ℕ) (y : Y) : (trimY m y).u = trim m y.u := by
  rw [Y.u_apply, Y.u_apply, trim, smul_add]
  rfl

/-- Requirements on the model operator (at a point of linearization):
no second component, regularity with some room allowed, preservation
of decay, and arbitrarily good commutation. -/
structure TailOp (k : ℕ) (M : Y → Force) : Prop where
  zero (y : Y) : RegularY k y → (M y).2 = 0
  fade (y : Y) : RegularY k y → FadeY y → Fade0 (M y).1
  mem (y : Y) : RegularY k y → (cdGauge (k-4)).mem (M y).1
  comm (y : Y) : RegularY k y →
    (M (trimY far y)).1 - trim far (M y).1 ≺₀g[cdGauge (k-4)] 1

section

variable (hd : Calendar.Solo l d)
include hd

theorem tailOp_of_eq (hloc : Carve.GasLocal d.1) (hk : 12 ≤ k) (hle : k ≤ l)
    {A B : Tensor → Tensor} {C : VField → Tensor}
    (hA : Conic (k-4+2) (k-4) A) (hB : Conic (k-4+2) (k-4) B)
    (hC : Conic (k-4+1) (k-4) C) {M : Y → Force}
    (he : ∀ y : Y, RegularY k y →
      M y = (A y.u - C y.a - dStressSeed d.1 (y.u, y.H) + B y.w, 0)) : TailOp k M where
  zero y hy := by rw [he y hy]
  fade y hy hf := by
    rw [he y hy]
    have h := mist_fade hd (by omega) hloc (hy.lower hk).seed hf.metric hf.H
    exact (((hA.fade hy.metric hf.metric (by omega)).sub
      (hC.fade hy.a hf.a (by omega))).sub h).add (hB.fade hy.w hf.w (by omega))
  mem y hy := by
    rw [he y hy]
    have hv := cdGauge_valid (n := 4) (E := EAlg.Ten ℝ) (k-4)
    exact hv.add_mem (hv.sub_mem
      (hv.sub_mem (hA.mem (lower_cd hy.metric (by omega))) (hC.mem (lower_cd hy.a (by omega))))
      (mist_mem hd hy.seed (by omega) (by omega) (by omega)))
      (hB.mem (lower_cd hy.w (by omega)))
  comm y hy := by
    have hv := cdGauge_evValid (n := 4) (E := EAlg.Ten ℝ) (k-4)
    refine (hv.add (hv.sub
      (hv.sub (hA.comm (lower_cd hy.metric (by omega))) (hC.comm (lower_cd hy.a (by omega))))
      (mist_comm hd hloc hy.seed (by omega) hk (by omega)))
      (hB.comm (lower_cd hy.w (by omega)))).congr ?_
    filter_upwards [hy.cut] with _ hp
    rw [he y hy, he _ hp, trim_metric]
    simp only [trim, smul_add, smul_sub]
    rw [add_sub_add_comm, sub_sub_sub_comm (A _), sub_sub_sub_comm]
    rfl

end

/-- Metric perturbations in the safe range. The statistical wave
itself lives where the weight is trivial. -/
structure Regular (k : ℕ) (d : Core) (Ω : Weight) (x : Tensor) (y : Y) : Prop where
  wave : (cdGauge k).mem x
  regularY : RegularY k y
  wave_fixed : Ω.val • x = x
  safe : Secure (d.g + Ω.val • pert x y)
  safe_wave : Secure (d.g + x)

section

variable {w : Tensor} (hd : Calendar.Solo l d) (hh : HatchOp d Ω r op)
include hd hh

theorem Regular.mem (hy : Regular k d Ω w y) (hle : k ≤ l) :
    (cdGauge k).mem (d.g + Ω.val • pert w y) :=
  (cdGauge_valid k).add_mem (solo_g hd (by omega))
    (hh.mem ((cdGauge_valid k).add_mem hy.regularY.metric hy.wave))

theorem Regular.tailOp (hy : Regular k d Ω w y)
    (hloc : Carve.GasLocal d.1) (hk : 12 ≤ k) (hle : k ≤ l) :
    TailOp k (modelWith op d w (Ω.val • y.u)) := by
  have hs := solo_secure hd
  have ha := (center_conic (k := k-4) (solo_g hd (by omega)) hs
    (solo_block hd (by omega))).conjugate hh.proper
  have hc := (gaugeZ_conic (k := k-4) (solo_block hd (by omega))).conjugate hh.proper
  have hb := delta_conic (k := k-4) (solo_g hd (by omega)) hs
    (lower_cd (hy.mem hd hh hle) (by omega)) hy.safe
    ((cdGauge_valid _).add_mem (solo_g hd (by omega)) (lower_cd hy.wave (by omega))) hy.safe_wave
  rw [pert, smul_add, hy.wave_fixed] at hb
  refine tailOp_of_eq hd hloc hk hle ha hb hc fun z hz => ?_
  have hd₂ := cd_two (solo_block hd (k := 2) (by omega)) le_rfl
  have hu := cd_two (hh.mem hz.metric) (by omega)
  have hv := (cd_two (hh.mem hz.a) (by omega)).of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)
  rw [modelWith, hh.equation _ (hz.lower (by omega)).ctrl, Y.ctrl_apply,
    centerOp]
  simp only [Prod.mk_add_mk, add_zero]
  rw [(gaugeZ_linear _).sub (gaugeC_isCd hd₂ hu) hv, ← add_sub_assoc, smul_sub]

end

/-- The physical reduced operator in perturbation variables
(no weight). The free command `a` goes through actual gauge
insertion `gaugeC d.block h - a`. -/
def reduced (d : Core) (h : Tensor) (a : VField) :=
  grav (d.g + h) + gaugeZ d.block (gaugeC d.block h - a)

/-- A neighboring macro and solution of the reduced equation to
match at the end. -/
structure Target (d s : Core) (h : Tensor) (a : VField) : Prop where
  clear : ClearCore s
  metric : Fade0 (d.g - s.g)
  block : Fade0 (d.block - s.block)
  high : (cdGauge 4).mem h
  command : (cdGauge 4).mem a
  equation : reduced s h a = 0

theorem Regular.fits (hd : Calendar.Solo l d) (hh : HatchOp d Ω r op)
    {w h : Tensor} {a : VField} (hy : Regular k d Ω w y) (hk : 4 ≤ k)
    (hs : Target d s h a) (hm : Fade0 (pert w y - h)) (ha : Fade0 (y.a - a)) :
    Fade0 (d.g + Ω.val • pert w y - (s.g + h)) ∧
    Fade0 (Ω.val⁻¹ • reduced d (Ω.val • pert w y) (Ω.val • y.a)) := by
  have h2 : 0+2 < 4 := by decide
  have hd := solo_clear hd
  have hg := twins hd.g hs.clear.g hs.metric h2
  have hb := twins hd.block hs.clear.block hs.block h2
  have hm' : (cdGauge k).mem (pert w y) :=
    (cdGauge_valid k).add_mem hy.regularY.metric hy.wave
  have hm := twins (hh.mem (lower_cd hm' hk)) hs.high
    (hm.congr ((hh.tail _).symm.sub (EventuallyEq.refl _ h))) h2
  have ha := twins (hh.mem (lower_cd hy.regularY.a hk)) hs.command
    (ha.congr ((hh.tail _).symm.sub (EventuallyEq.refl _ a))) (by decide : 0+1 < 4)
  have hg := hg.add hm
  refine ⟨hg.fade, ?_⟩
  have hf : Fade0 (reduced d (Ω.val • pert w y) (Ω.val • y.a) - reduced s h a) :=
    ((hg.grav hy.safe).add
      ((hb.lower (by decide)).gaugeZ ((hb.gaugeC hm).sub ha))).fade
  rw [hs.equation, sub_zero] at hf
  refine hf.congr ?_
  filter_upwards [rad_right.eventually (eventually_ge_atTop r)] with x hx
  rw [Pi.smul_apply', Pi.inv_apply, hh.near x hx, inv_one, one_smul]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Shell
