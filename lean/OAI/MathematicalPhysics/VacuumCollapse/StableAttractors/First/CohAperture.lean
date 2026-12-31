module
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CohCone
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Root
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfVenue
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfRootSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorOp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorEst
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSafe
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Off-shell response: the multiplier and path estimates for D6

We retain frequencies up to `N^θ` (in units of `N`) and invert L when
the dispersion polynomial exceeds `N^-θ` in size, paying `N^θ`
for the response amplitude. Path estimates include both the general
regime (a little power loss per derivative) and angular tracking
(no derivative loss). The latter uses *relative* estimates, available
even for almost opposite frequencies by Cone.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false
open scoped Accelerate FastAdditive

namespace Coh.Freeze.Angle
open scoped Dominance StableAttractors.Price

open Stat Tay.Component
attribute [local instance] Run.curr

open Filter Topology
open First.Mass

/-! ### The aperture and point kernels -/

@[expose] public section

def ball {d : ℕ} (x : X d) := DSS.bump (len x)
def disk (x : ℝ) := DSS.bump (x^2)

variable [Trial]

def upper (k : X 4) := ball ((freq^θ)⁻¹ • k)
def stop (g : Mat 4) (k : X 4) := disk (freq^θ * Root.q g k)
def aperture (g : Mat 4) (k : X 4) := upper k * (1 - stop g k)

/-- Off-shell multiplier (scaled by N², input frequency in wavelength units).
Negative sign included. -/
def aim (g : Mat 4) (k : X 4) (p : Mat 4) : Mat 4 :=
  (-aperture g k * (Root.q g k)⁻¹) • Root.res g k p

def auxiliary (c : Cell) : Box :=
  fun p r z => aim (c.g z.1) z.2 (unit r) p.1 p.2

variable (g : Mat 4) (l : X 4) (r : Mat 4) (k : X 4) (p : Mat 4)

/-- Remaining defect of cancellation of the quadratic source. -/
def error : Mat 4 := (1 - aperture g (l+k)) • drive g l r k p

/-- Cubic loop. -/
def coil : Mat 4 :=
  (3 : ℝ) • Tay.tsym g (-l) r l r k p +
  (4 : ℝ) • Tay.qsym g (-l) r (l+k) (aim g (l+k) (drive g l r k p))

end

lemma linear_scale {f : Mat 4 → Mat 4} (t : ℝ) (h : Tay.Linear ℝ f) :
    Tay.Linear ℝ (fun p => t • f p) :=
  (t • (h.mk' f)).isLinear

lemma bump_one {t : ℝ} (h : t ≤ 1) : DSS.bump t = 1 :=
  Real.smoothTransition.one_of_one_le (by price)
lemma bump_zero {t : ℝ} (h : 2 ≤ t) : DSS.bump t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by price)

public lemma ball_one {d : ℕ} {x : X d} (h : len x ≤ 1) : ball x = 1 := bump_one h
public lemma ball_zero {d : ℕ} {x : X d} (h : 2 ≤ len x) : ball x = 0 := bump_zero h

section
variable [Trial] (g : Mat 4) (l : X 4) (r : Mat 4) (k : X 4) (p : Mat 4)

lemma aim_linear : Tay.Linear ℝ (aim g k) :=
  linear_scale _ ⟨Root.res_spec.add g k, Root.res_spec.smul g k⟩

lemma auxiliary_apply (c : Cell) (x : X 4) :
    apply (auxiliary c) x k p = aim (c.g x) k p := by
  funext i j
  rw [expand_unit (aim_linear ..) p (i, j)]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

lemma aim_solves {g : Mat 4} (hg : Temporal g) :
    Tay.lsym g k (aim g k p) = (-aperture g k) • p := by
  rw [aim, (Tay.lsym_linear ..).map_smul]
  by_cases h : Root.q g k = 0
  · have hs : stop g k = 1 := bump_one (by simp [h])
    simp [aperture, hs]
  · have hk : k ≠ 0 := by rintro rfl; simp [Root.q, Mat.bil] at h
    rw [Root.res_spec.right hg hk, smul_smul, mul_assoc, inv_mul_cancel₀ h, mul_one]

public lemma auxiliary_defect {c : Cell} {x : X 4} (hg : Temporal (c.g x)) :
    defect (c.g x) (auxiliary c) x l r k p = error (c.g x) l r k p := by
  rw [defect, response, error, auxiliary_apply, aim_solves _ _ hg, sub_smul, neg_smul,
    one_smul]
  abel

public lemma auxiliary_loop (c : Cell) (x : X 4) :
    loop (c.g x) (auxiliary c) x l r k p = coil (c.g x) l r k p := by
  rw [loop, response, coil, auxiliary_apply]

lemma drive_scale (t : ℝ) :
    drive g l (t • r) k p = t • drive g l r k p := by
  rw [drive, drive, (Tay.qsym_linear₁ ..).map_smul, smul_comm]

lemma drive_linear : Tay.Linear ℝ (drive g l r k) :=
  linear_scale _ (Tay.qsym_linear₂ ..)

public lemma error_scale (t : ℝ) :
    error g l (t • r) k p = t • error g l r k p := by
  rw [error, error, drive_scale, smul_comm]

public lemma error_linear : Tay.Linear ℝ (error g l r k) :=
  linear_scale _ (drive_linear ..)

public lemma coil_scale (t : ℝ) :
    coil g l (t • r) k p = (t^2) • coil g l r k p := by
  rw [coil, coil, (Tay.tsym_linear₁ ..).map_smul, (Tay.tsym_linear₂ ..).map_smul,
    drive_scale, (aim_linear ..).map_smul, (Tay.qsym_linear₁ ..).map_smul,
    (Tay.qsym_linear₂ ..).map_smul, smul_add, smul_comm (t^2) 3, smul_comm (t^2) 4,
    pow_two, mul_smul, mul_smul]

public lemma coil_linear : Tay.Linear ℝ (coil g l r k) := by
  have Q := (Tay.qsym_linear₂ g (-l) r (l+k)).comp ((aim_linear g (l+k)).comp (drive_linear g l r k))
  have T := Tay.tsym_linear₃ g (-l) r l r k
  exact ((3 : ℝ) • T.mk' _ + (4 : ℝ) • Q.mk' _).isLinear

public lemma coil_symm : (coil g l r k p).Symm := by
  rw [← Tay.sym_eq_iff, coil, Tay.qsym, Tay.tsym, Tay.sym_linear.map_add,
    Tay.sym_linear.map_smul, Tay.sym_linear.map_smul, Tay.sym_linear.map_neg,
    Tay.sym_linear.map_neg, Tay.sym_quad, Tay.sym_cub]

lemma aim_neg : aim g (-k) p = aim g k p := by
  have h := Root.res_spec.homo g k (t := -1) (by simp)
  rw [neg_one_smul] at h
  simp only [aim, aperture, stop, upper, ball, Root.q, smul_neg, len_neg, h,
    Mat.bil_neg_left, Mat.bil_neg_right, neg_neg]

public lemma coil_neg {g : Mat 4} (hg : Temporal g) :
    coil g (-l) r (-k) p = coil g l r k p := by
  have hm := hg.isMetric
  have hq (l r k p) : Tay.qsym g (-l) r (-k) p = Tay.qsym g l r k (p : Mat 4) := by
    simpa using Tay.qsym_smul hm (-1) l r k p
  have ht : Tay.tsym g (- -l) r (-l) r (-k) p = Tay.tsym g (-l) r l r k p := by
    simpa using Tay.tsym_smul hm (-1) (-l) r l r k p
  rw [coil, coil, drive, drive, ht, ← neg_add, aim_neg, hq, hq, low, low, smul_neg, len_neg]

end

/-! ### Geometry for path estimates

All symbols will be estimated after pullback to generic parameters.
`InBank` collects the needed information on the metric value, a Stage
also tracks its smooth estimates.
-/

variable [Run]
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
variable {z : ℋ E} {w : ℋ (ι → ℝ)} {g : ℋ (E → Mat 4)}

section
variable {c : ℋ Cell} {x : ℋ (E → X 4)}

public lemma stage (hc : Roll.Background c) (hne : Ev (x z ≠ 0)) (hx : S z w (len (x z)) x) :
    Stage z w (fun v => c.g (x v)) :=
  ⟨hc.climate.banked hne, (hc.climate.metric _ hne).comp (hx.drift.fits (fun _ => by dominance))⟩

public lemma near (hc : Roll.Background c) (hne : Ev (x z ≠ 0)) (hx : S z w (len (x z)) x) :
    Ev (∀ᶠ v in 𝓝 z, Temporal (c.g (x v))) := by
  evt [hc.climate.temporal, hne, hx.uc.continuous] with t h k
  exact (k.eventually_ne h).mono fun _ hi => (t _ hi).1

end

/-! ### Vertex symbols -/

variable {l k : ℋ (E → X 4)} {r p : ℋ (E → Mat 4)} {s : ℋ ℝ}

lemma Stage.base (hg : Stage z w g) :
    S z w 1 (fun v => Tay.base (g v)) :=
  hg.metric.clm Tay.base_linear.mk'.toContinuousLinearMap

lemma Stage.base_det (hg : Stage z w g) :
    N.g.Dom (fun [Cur] => (1 : ℝ)) (Tay.met (Tay.base (g z))).det :=
  hg.banked.det.congr_right <| hg.banked.temporal.mono fun t => by
    rw [Tay.met_base t.lorentz.symm]

lemma Stage.coeff (hg : Stage z w g) :
    S z w 1 (fun v => Tay.q (Tay.base (g v))) ∧
    S z w 1 (fun v => Tay.t (Tay.base (g v))) :=
  ⟨(Tay.q_est hg.base.val hg.base_det).comp (f := fun v => Tay.base (g v))
      hg.base.drift.fits_one,
   (Tay.t_est hg.base.val hg.base_det).comp (f := fun v => Tay.base (g v))
      hg.base.drift.fits_one⟩

lemma expo (hk : S z w 1 k) (hp : S z w s p) (i : Tay.Slot) :
    S z w s (fun v => Tay.expo (k v) (p v) i) := by
  have h (l : List (Fin 4)) : S z w 1 (fun v => (l.map (k v)).prod) := by
    induction l with
    | nil => simpa using Gauge.Sym.fixed 1
    | cons a l ih => simpa using (hk.apply a).mul ih
  simpa [Tay.expo] using (h i.1.word).smul ((hp.apply i.2.1).apply i.2.2)

lemma Stage.qsym (hg : Stage z w g) (hl : S z w 1 l) (hr : S z w 1 r)
    (hk : S z w 1 k) (hp : S z w s p) :
    S z w s (fun v => Tay.qsym (g v) (l v) (r v) (k v) (p v)) := by
  simp only [Tay.qsym, Tay.quad, Tay.cx_real]
  refine Gauge.Sym.neg (Gauge.Sym.sum _ fun i _ => Gauge.Sym.sum _ fun j _ => ?_)
  simpa using ((expo hl hr i).mul (expo hk hp j)).smul ((hg.coeff.1.apply i).apply j)

lemma Stage.tsym (hg : Stage z w g) (hl : S z w 1 l) (hr : S z w 1 r)
    (hk : S z w 1 k) (hp : S z w 1 p) :
    S z w 1 (fun v => Tay.tsym (g v) (-(l v)) (r v) (l v) (r v) (k v) (p v)) := by
  simp only [Tay.tsym, Tay.cub, Tay.cx_real]
  refine Gauge.Sym.neg (Gauge.Sym.sum _ fun i _ =>
    Gauge.Sym.sum _ fun j _ => Gauge.Sym.sum _ fun h _ => ?_)
  simpa using (((expo hl.neg hr i).mul (expo hl hr j)).mul (expo hk hp h)).smul
    (((hg.coeff.2.apply i).apply j).apply h)

lemma res_scaled (hg : Stage z w g) (hk : S z w 1 k) (hl : N.Lo 0 (k z)) (hp : S z w 1 p) :
    S z w 1 (fun v => Root.res (g v) (k v) (p v)) := by
  let := Root.matAxes (d := 4) (e := 4)
  exact (hg.banked.sym_res
    ⟨by dominance only [hk.val], hl⟩ (show N.Bd 0 (p z) by dominance only [hp.val])).comp
    (f := fun v => (g v, k v, p v)) (hg.metric.prodMk (hk.prodMk hp)).drift.fits_one

lemma Stage.res (hg : Stage z w g) (hk : S z w ‖k z‖ k) (hne : Ev (k z ≠ 0)) (hp : S z w 1 p) :
    S z w 1 (fun v => Root.res (g v) (k v) (p v)) := by
  have hs : S z w 1 (fun v => ‖k z‖⁻¹ • k v) :=
    ((Gauge.Sym.const .refl).smul hk).mono (by dominance)
  apply (res_scaled hg hs (by dominance! only [hne]) hp).congr
  evt [hne] with h
  exact .of_forall fun _ => by
    dsimp
    rw [Root.res_spec.homo _ _ (inv_ne_zero (norm_ne_zero_iff.mpr h))]

/-! ### Cutoffs

For compactly supported/pathwise constant cutoffs it suffices to
pay derivatives of the argument when it is O(1). -/

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
open scoped ContDiff

lemma cutoff {b : F → ℝ} (hb : ContDiff ℝ ∞ b)
    (hout : ∀ x, 2 < ‖x‖ → ∃ c : ℝ, ‖c‖ ≤ 1 ∧ b =ᶠ[𝓝 x] fun _ => c)
    {u : ℋ (E → F)} (hu : S z w (1+‖u z‖) u) :
    S z w 1 (fun v => b (u v)) := by
  by_cases h : Ev (‖u z‖ ≤ 2)
  · apply (hu.mono (show N.g.Dom (1+‖u z‖) 1 by dominance only [h])).drift.smooth
      (fun _ _ => hb.contDiffAt)
    refine Gauge.Safe.of_compact (isCompact_closedBall 0 2) ?_
    evt [h] with h
    exact mem_closedBall_zero_iff.mpr h
  · have e : Ev (‖b (u z)‖ ≤ 1 ∧ (fun v => b (u v)) =ᶠ[𝓝 z] fun _ => b (u z)) := by
      evt [Ev.not_iff.mpr h, hu.uc.continuous] with h hu
      obtain ⟨c, hc, he⟩ := hout _ (not_le.mp h)
      rw [he.self_of_nhds]
      exact ⟨hc, hu.eventually he⟩
    obtain ⟨hb, he⟩ := Ev.and_iff.mp e
    exact (Gauge.Sym.const (by dominance only [hb])).congr he

omit [Run] in
lemma bump_smooth : ContDiff ℝ ∞ DSS.bump :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

public lemma ball_sym {d : ℕ} {u : ℋ (E → X d)} (hu : S z w (1+‖u z‖) u) :
    S z w 1 (fun v => ball (u v)) := by
  refine cutoff ?_ ?_ hu
  · rw [contDiff_iff_contDiffAt]
    intro x
    obtain rfl | h := eq_or_ne x 0
    · apply (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
      exact (continuous_len.continuousAt.eventually (gt_mem_nhds
        (show len (0 : X d) < 1 by simp))).mono fun _ h => ball_one h.le
    · exact bump_smooth.contDiffAt.comp x (contDiffAt_len h)
  · intro x h
    exact ⟨0, by simp, (continuous_norm.continuousAt.eventually (lt_mem_nhds h)).mono
      fun _ hx => ball_zero (hx.le.trans (norm_le_len _))⟩

lemma disk_sym {u : ℋ (E → ℝ)} (hu : S z w (1+‖u z‖) u) :
    S z w 1 (fun v => disk (u v)) := by
  refine cutoff (bump_smooth.comp (contDiff_id.pow 2)) ?_ hu
  intro x h
  exact ⟨0, by simp, (continuous_norm.continuousAt.eventually (lt_mem_nhds h)).mono
    fun _ hx => bump_zero (by simpa only [Real.norm_eq_abs, sq_abs, id] using
      (show (2 : ℝ) ≤ (2 : ℝ)^2 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hx.le 2))⟩

public lemma transition_sym {u : ℋ (E → ℝ)} (hu : S z w (1+‖u z‖) u) :
    S z w 1 (fun v => Real.smoothTransition (u v)) := by
  refine cutoff Real.smoothTransition.contDiff ?_ hu
  intro x h
  rcases lt_abs.mp h with h | h
  · exact ⟨1, by simp, (lt_mem_nhds h).mono fun _ hx =>
      Real.smoothTransition.one_of_one_le (by price)⟩
  · exact ⟨0, by simp, (gt_mem_nhds (show x < 0 by price)).mono fun _ hx =>
      Real.smoothTransition.zero_of_nonpos hx.le⟩

end

/-! ### Relative estimates with softening

The single scale N^-θ suffices as a floor for both frequency and q
in relative estimates. It is at least as fine as the inner low cut.
-/

omit [Run] in
public lemma constants : θ = 1e-8 ∧ small = 1e-6 := ⟨rfl, rfl⟩

abbrev floorSize {F : Type} [Norm F] [Trial] (x : F) := freq ^ (-θ) + ‖x‖

structure Tracking (z : ℋ E) (w : ℋ (ι → ℝ)) (g : ℋ (E → Mat 4)) (k : ℋ (E → X 4)) :
    Prop where
  wave : S z w (floorSize (k z)) k
  q : S z w (floorSize (Root.q (g z) (k z))) (fun v => Root.q (g v) (k v))

lemma low_sym (hk : S z w (floorSize (k z)) k) :
    S z w 1 (fun v => low (k v)) := by
  have h := ball_sym (u := fun v => (freq^Iexp)⁻¹ • freq • k v) (z := z) (w := w)
    (((Gauge.Sym.const .refl).smul ((Gauge.Sym.const .refl).smul hk)).mono
      (by unfold floorSize Iexp; dominance! only [power_info, constants]))
  apply h.congr
  evt [power_info.2.1] with hp
  exact .of_forall fun _ => by
    simp [ball, low, div_eq_inv_mul, abs_of_pos (Real.rpow_pos_of_pos hp Iexp)]

lemma Tracking.stop_sym (ht : Tracking z w g k) :
    S z w 1 (fun v => stop (g v) (k v)) :=
  disk_sym (((Gauge.Sym.const .refl).mul ht.q).mono
    (by unfold floorSize; dominance only [power_info, constants]))

lemma Tracking.aperture_sym (ht : Tracking z w g k) :
    S z w 1 (fun v => aperture (g v) (k v)) := by
  have h : S z w 1 (fun v => upper (k v)) :=
    ball_sym (((Gauge.Sym.const .refl).smul ht.wave).mono
      (by unfold floorSize; dominance only [power_info, constants]))
  simpa [aperture] using h.mul ((Gauge.Sym.fixed (1 : ℝ)).sub ht.stop_sym)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.InBank.recover {m : ℋ (Mat 4)} (hm : InBank m) {k : ℋ (X 4)}
    (h : Ev (1 ≤ (freq^θ * Root.q m k)^2)) :
    N.Lo (-θ) (Root.q m k) ∧ Ev (Root.q m k ≠ 0) ∧ N.Lo (-θ) k ∧ Ev (k ≠ 0) := by
  have hk : N.g.Dom k ‖k‖ := by dominance
  unfold Root.q at h ⊢
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    dominance! only [h, hm.adm.inv.bil hk hk, power_info, constants]

lemma Tracking.aim_sym (ht : Tracking z w g k) (hg : Stage z w g) (hp : S z w 1 p) :
    S z w (floorSize (Root.q (g z) (k z)))⁻¹ (fun v => aim (g v) (k v) (p v)) := by
  by_cases h : Ev (1 ≤ (freq^θ * Root.q (g z) (k z))^2)
  · obtain ⟨lq, nq, lk, nk⟩ := hg.banked.recover h
    have res := hg.res (ht.wave.mono (by unfold floorSize; dominance only [lk, power_info]))
      nk hp
    have denom := ht.q.inv (by unfold floorSize; dominance only [lq, power_info]) nq
    simpa [aim] using (ht.aperture_sym.neg.mul denom).smul res
  -- Stopped entirely by the dispersion cutoff.
  · apply Gauge.Sym.zero.congr
    evt [Ev.not_iff.mpr h, ht.q.uc.continuous] with h hq
    filter_upwards [((continuousAt_const.mul hq).pow 2).eventually (gt_mem_nhds (not_le.mp h))]
      with v hv
    have he : stop (g v) (k v) = 1 := bump_one hv.le
    simp [aim, aperture, he]

section
variable (ht : Tracking z w g (fun v => l v + k v)) (hg : Stage z w g)
  (hl : S z w 1 l) (hr : S z w 1 r) (hk : S z w 1 k) (hp : S z w 1 p)
include ht hg hl hr hk hp

lemma drive_sym : S z w 1 (fun v => drive (g v) (l v) (r v) (k v) (p v)) := by
  exact (((Gauge.Sym.fixed (1 : ℝ)).sub (low_sym ht.wave)).smul
    (hg.qsym hl hr hk hp)).mono (by dominance)

lemma error_sym : S z w 1 (fun v => error (g v) (l v) (r v) (k v) (p v)) := by
  exact (((Gauge.Sym.fixed (1 : ℝ)).sub ht.aperture_sym).smul
    (drive_sym ht hg hl hr hk hp)).mono (by dominance)

lemma coil_sym :
    S z w (1+(floorSize (Root.q (g z) (l z + k z)))⁻¹)
      (fun v => coil (g v) (l v) (r v) (k v) (p v)) := by
  have ha := ht.aim_sym hg (drive_sym ht hg hl hr hk hp)
  have ht₁ := (Gauge.Sym.fixed (3 : ℝ)).smul (hg.tsym hl hr hk hp)
  have ht₂ := (Gauge.Sym.fixed (4 : ℝ)).smul (hg.qsym hl.neg hr (hl.add hk) ha)
  exact (ht₁.mono (by unfold floorSize; dominance only [power_info])).add
    (ht₂.mono (by unfold floorSize; dominance only [power_info]))

end

/-! ### Crude estimates

Without angular tracking, pay an extra N^small per derivative. -/

@[expose] public def relax {ι : Type} [Trial] (w : ι → ℝ) (i : ι) := freq ^ small * w i

lemma relax_dom (i : ι) : N.g.Dom (w i) (relax w i) := by
  unfold relax
  dominance only [power_info, constants]

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℋ (E → F)}

lemma S.relax_cost (hf : S z w s f) : S z (relax w) s f := hf.cost relax_dom

lemma S.weaken_size (hf : S z w s f) (hs : N.Bd (2*θ) s) :
    S z (relax w) (floorSize (f z)) f := by
  refine Gauge.Drift.sym ⟨hf.uc, ?_⟩ (by unfold floorSize; dominance only [power_info])
  intro j h _ _
  apply (hf.bound j le_top).trans
  match j with
  | [] => contradiction
  | i :: j =>
    simp only [List.map_cons, List.prod_cons]
    change N.g.Dom _ (floorSize (f z) * (freq^small * w i * (j.map (relax w)).prod))
    have tail : N.g.Dom (j.map w).prod (j.map (relax w)).prod :=
      Gauge.Dom.list_prod _ fun i _ => relax_dom i
    unfold floorSize
    dominance only [tail, hs, power_info, constants]

end

lemma Stage.lose (hg : Stage z w g) : Stage z (relax w) g :=
  ⟨hg.banked, hg.metric.relax_cost⟩

lemma Stage.track (hg : Stage z w g) (hk : S z w s k) (hs : N.Bd θ s) :
    Tracking z (relax w) g k :=
  ⟨hk.weaken_size (by dominance only [hs, constants]),
    S.weaken_size (hk.q hg) (by dominance only [hs])⟩

public lemma Stage.crude (hg : Stage z w g) (hl : S z w 1 l) (hr : S z w 1 r)
    (hk : S z w 1 k) (hp : S z w 1 p) :
    S z (relax w) 1 (fun v => error (g v) (l v) (r v) (k v) (p v)) ∧
    S z (relax w) (freq^θ) (fun v => coil (g v) (l v) (r v) (k v) (p v)) := by
  have h := hg.track (hl.add hk) (by dominance only [constants])
  refine ⟨error_sym h hg.lose hl.relax_cost hr.relax_cost hk.relax_cost hp.relax_cost,
    (coil_sym h hg.lose hl.relax_cost hr.relax_cost hk.relax_cost hp.relax_cost).mono ?_⟩
  unfold floorSize
  dominance only [power_info, constants]

/-! ### The auxiliary multiplier -/

section
variable {d : ℕ} {a b : ℋ ℝ} {z : ℋ (X 4 × X d)}

@[expose] public def fees (x : X 4) (b : ℝ) : Fin 4 ⊕ Fin d → ℝ :=
  Sum.elim (fun _ => (len x)⁻¹) (fun _ => b)

public lemma fees_fst (h : Ev (z.1 ≠ 0)) :
    S z (fees z.1 b) (len z.1) Prod.fst := by
  refine Gauge.Drift.sym ?_ (sizes z.1).2.1
  refine Gauge.Drift.of_linear (ContinuousLinearMap.fst ℝ (X 4) (X d)) ?_
  rintro (i | j) <;>
    simp only [axis_inl, axis_inr, ContinuousLinearMap.coe_fst', fees, Sum.elim_inl, Sum.elim_inr]
  · dominance only [sizes z.1, h]
  · dominance

public lemma fees_snd (hz : N.g.Dom z.2 a) (hb : N.Lo 0 (a*b)) :
    S z (fees z.1 b) a Prod.snd := by
  refine Gauge.Drift.sym ?_ hz
  refine Gauge.Drift.of_linear (ContinuousLinearMap.snd ℝ (X 4) (X d)) ?_
  rintro (i | j) <;>
    simp only [axis_inl, axis_inr, ContinuousLinearMap.coe_snd', fees, Sum.elim_inl, Sum.elim_inr]
  · dominance
  · dominance only [hb]

end

section
variable {c : ℋ Cell} {z : ℋ (X 4 × X 4)}

lemma interior (hc : Roll.Background c) (hz : Ev (z.1 ≠ 0)) (hk : N.Bd θ z.2)
    (i j : Index) :
    S z (relax (fees z.1 1)) (freq^small) (auxiliary c i j) := by
  have hg := stage hc hz (fees_fst (b := 1) hz)
  have hs : S z (fees z.1 1) (freq^θ) Prod.snd :=
    fees_snd (by dominance only [hk, power_info]) (by dominance only [power_info, constants])
  have ht := hg.track hs (by dominance only [power_info])
  have ha := ht.aim_sym hg.lose (Gauge.Sym.fixed (unit j))
  exact ((ha.apply i.1).apply i.2).mono
    (by unfold floorSize; dominance only [power_info, constants])

lemma exterior (hk : ¬ N.Bd θ z.2) (i j : Index) :
    Ev (auxiliary c i j =ᶠ[𝓝 z] fun _ => 0) := by
  have h : Ev (2 < len ((freq^θ)⁻¹ • z.2)) := by
    dominance only [power_info, sizes ((freq^θ)⁻¹ • z.2), hk]
  evt [h] with h
  have cont : Continuous (fun y : X 4 × X 4 => len ((freq^θ)⁻¹ • y.2)) := by fun_prop
  filter_upwards [cont.continuousAt.eventually (lt_mem_nhds h)] with y hy
  have he : upper y.2 = 0 := ball_zero hy.le
  simp [auxiliary, aim, aperture, he]

public lemma auxiliary_tame (hc : Roll.Background c) (i j : Index) :
    Tame small (auxiliary c i j) where
  sym z hz := by
    by_cases hk : N.Bd θ z.2
    · apply (interior hc hz hk i j).cost
      rintro (_ | _) <;> simp [relax, fees, div_eq_mul_inv, Gauge.Dom.refl]
    · exact Gauge.Sym.zero.congr (exterior hk i j)
  upper z _ ha := by
    have h : N.Bd θ z.2 := by
      by_contra hk
      apply Ev.const_iff.mp
      evt [ha, exterior (c := c) hk i j] with ha he
      exact ha he.self_of_nhds
    dominance only [h, constants]
  even := Ev.all (by intros; simp [auxiliary, aim_neg])

public lemma auxiliary_lower (hc : Roll.Background c) (hz : Ev (z.1 ≠ 0)) (i j : Index)
    (ha : Ev (auxiliary c i j z ≠ 0)) :
    N.Lo (-small) z.2 := by
  have h : Ev (1 ≤ (freq^θ * Root.q (c.g z.1) z.2)^2) := by
    evt [ha] with ha
    by_contra! h
    have he : stop (c.g z.1) z.2 = 1 := bump_one h.le
    simp [auxiliary, aim, aperture, he] at ha
  dominance only [((hc.climate.banked hz).recover h).2.2.1, constants]

public lemma auxiliary_echo (hc : Roll.Background c) (i j : Index) :
    Ev (DSS.echoSym per (entry (auxiliary c) i j)) := by
  evt [hc.inputs.per_g] with e
  intro k x
  simp [entry, auxiliary, e x]

end

/-! ### Sharp estimates -/

section
variable {ξ η : ℋ (X 3)} {m : ℋ (Mat 4)} {ζ : ℋ (E → X 3)}

public lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.InBank.stage (hm : InBank m) : Stage z w (fun _ => m) :=
  ⟨hm, Gauge.Sym.const hm.adm.bd⟩

public lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.InBank.cone_bd (hm : InBank m) (hx : N.Mag 0 ξ) (a : Bool) :
    N.g.Dom (sign a (cone m ξ)) 1 :=
  (S.sign ((hm.stage (E := ℝ) (z := 0) (w := 1)).cone_sym
    (Gauge.Sym.const (by dominance only [hx])) hx.2) a).val

public lemma Stage.coil_sharp (hg : Stage z w g)
    (hn : Ev (∀ᶠ v in 𝓝 z, Temporal (g v))) (hz : S z w 1 ζ)
    (hx : N.Mag 0 (ζ z)) (hy : N.Mag 0 η) (a b : Bool)
    (hr : S z w 1 r) (hp : S z w 1 p) :
    S z w (tariff (ζ z) η) (fun v =>
      coil (g v) (sign a (cone (g v) (align (ζ z) (ζ v) η))) (r v)
        (sign b (cone (g v) (ζ v))) (p v)) := by
  have hq := q_lower hg.banked.adm hx hy a b
  have ht : Tracking z w g
      (fun v => broken (g v) (ζ v) (align (ζ z) (ζ v) η) a b) := by
    constructor
    · simp only [align_self]
      exact (Align.broken_rel hx hz (by simp) hg hy a b).mono
        (by unfold floorSize; dominance only [power_info])
    · simp only [align_self]
      exact (Align.q_rel hx hz (by simp) hg hy hn a b).mono
        (by unfold floorSize; dominance only [hq, power_info])
  have hk := S.sign (hg.cone_sym hz hx.2) b
  have hy' := Align.map_sym hx hz (Gauge.Sym.const
    (show N.g.Dom η 1 by dominance only [hy]))
  have hl := S.sign (hg.cone_sym hy' (by simpa [align_self] using hy.2)) a
  refine (coil_sym ?_ hg hl hr hk hp).mono ?_
  · exact ht
  · simp only [align_self]
    unfold broken at hq
    unfold tariff floorSize
    dominance! only [hq, power_info, constants, gap_info (nz hx) (nz hy)]

public lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.InBank.error_sharp (hm : InBank m)
    (hx : N.Mag 0 ξ) (hy : N.Mag 0 η) (a b : Bool)
    {r p : ℋ (Mat 4)} (hr : N.g.Dom r 1) (hp : N.g.Dom p 1) :
    N.g.Dom (‖error m (sign a (cone m η)) r (sign b (cone m ξ)) p‖^2)
      (freq ^ (-θ) * tariff ξ η) := by
  have hl := hm.cone_bd hy a
  have hk := hm.cone_bd hx b
  by_cases h : Ev ((freq^θ * Root.q m (broken m ξ η a b))^2 ≤ 2)
  · have he := ((hm.stage (E := ℝ) (z := 0) (w := 1)).crude
      (Gauge.Sym.const hl) (Gauge.Sym.const hr)
      (Gauge.Sym.const hk) (Gauge.Sym.const hp)).1.val
    unfold tariff
    dominance! only [h, he, power_info, gap_info (nz hx) (nz hy), q_lower hm.adm hx hy a b]
  · have hb : N.g.Dom (broken m ξ η a b) 1 := hl.add hk
    have hs : Ev (len ((freq^θ)⁻¹ • broken m ξ η a b) ≤ 1) := by
      dominance only [hb, power_info, constants, sizes ((freq^θ)⁻¹ • broken m ξ η a b)]
    have he : Ev (error m (sign a (cone m η)) r (sign b (cone m ξ)) p = 0) := by
      evt [hs, Ev.not_iff.mpr h] with hs h
      rw [error, ← broken, aperture, stop, disk, bump_zero (not_le.mp h).le,
        upper, ball_one hs]
      simp
    dominance only [he]

end

end Coh.Freeze.Angle

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
