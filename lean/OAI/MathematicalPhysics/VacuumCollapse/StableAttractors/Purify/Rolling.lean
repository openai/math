module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Purify.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric

/-!
# Rolling along the characteristic

Projecting a curve in the thin sheet to the characteristic.
It becomes `Rolling`, realizing a free leg. We get the
consequences of the path criterion for such curves (`traveled`).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Purify

set_option autoImplicit false
open scoped Accelerate FastAdditive

section
variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Instantaneous regularity and velocity to a given accuracy. -/
structure Rate (K : Scale) (y : ℋ (ℝ → E)) (t : ℋ ℝ) (p : ℝ) (v : ℋ E) : Prop where
  cont : Ev (CAt 1 y t)
  error : K.Bd p (deriv y t - v)

variable {K : Scale} {y : ℋ (ℝ → E)} {t : ℋ ℝ} {p a b : ℝ} {v : ℋ E}

theorem Rate.mono (h : Rate K y t p v) (e : p ≤ a) : Rate K y t a v :=
  ⟨h.cont, h.error.mono e⟩

theorem Rate.map [Axes E ι] [Fintype ι] {f : ℋ (E → F)}
    (h : Rate K y t p v) (hf : K.Wander a b f (y t)) :
    Rate K (f ∘ y) t (b + a + p) (fderiv ℝ f (y t) v) := by
  have hd := hf.uc 1 le_top
  constructor
  · evt [h.cont, hd] with hy hf; exact hf.comp t hy
  · refine ((Gauge.Sym.fderiv_of_pd hf.kpd).kval.clm_apply h.error).congr ?_
    evt [h.cont, hd] with hy hf
    rw [fderiv_comp_deriv t hf.diff1 hy.diff1, map_sub]

private theorem Rate.clm [Axes E ι] [Fintype ι] (h : Rate K y t p v) (π : E →L[ℝ] F) :
    Rate K (π ∘ y) t p (π v) := by
  have hf : K.Wander 0 (-0) π (y t) := (Gauge.Drift.kid _).clm π
  simpa only [ContinuousLinearMap.fderiv, neg_zero, zero_add] using h.map hf

end

open Ray (dil)

namespace Lens
open scoped Dominance Price
variable {α ι : Type} [Fintype ι] [DecidableEq ι] (L : Lens α ι)

local notation "d" => L.m.d
local notation "q" => L.target.q

/-- Instantaneous conditions to roll along the characteristic. -/
structure Rolling (z : ℋ (ℝ → Phase)) (t : ℋ ℝ) : Prop extends
    L.Null (z t), Rate L.K z t (-d-0.0001) (L.V (z t)) where
  clock : Ev ((z t).1 0 = t)

variable {L} {z : ℋ (ℝ → Phase)} {t : ℋ ℝ}

/-- Projecting a curve onto the characteristic. -/
theorem Thin.roll (h : L.Thin (z t)) (hv : Rate L.K z t (-d-0.0002) (L.V (z t)))
    (ht : Ev ((z t).1 0 = t)) :
    L.Rolling (L.project ∘ z) t := by
  have m := hv.map h.sheet.regular_project
  refine ⟨h.sheet.projection, ⟨m.cont, ?_⟩, by simpa only [Function.comp_apply, horizontal]⟩
  have h₁ := h.sheet.push_velocity h.small
  have h₂ := h.sheet.change_vel (by price) h.close
  exact (m.error.mono (by price)).sub_tri
    ((h₁.mono (by price)).sub_tri (h₂.sub_flip.mono (by price)))

/-! ## From rolling to free leg

For an instant of rolling we have to track velocity errors
in three coordinate systems.
* `residual` is direct (lens coordinates are scaled residual coordinates).
* `full` uses the change of coordinates F.
* `spatial_control` uses full coordinates then projects to spatial phase space,
  also changing sign if necessary to be on the future branch.

The exact velocity fields lift by `Geometry`.
Applying `Rate.map` transports the errors, all at zero or tiny positive cost.
-/

private def spatial : Phase →L[ℝ] Ray.Phase 3 := (X.tailL 3).prodMap (X.tailL 3)

namespace Rolling
open scoped EvRW

/-- Rescale frequency and put a control in the game format. -/
private theorem control {n : ℕ} {y : ℋ (ℝ → Ray.Phase n)} {w v : ℋ (Ray.Phase n)}
    {s : ℋ ℝ} (h : Rate L.K y t (-d-0.00005) v)
    (hl : L.K.Lo (-1e-6) (y t).2)
    (he : Ev (w = dil s v)) :
    L.Controls L.m t (fun u => (y u).1) (fun u => s • (y u).2) w := by
  evrw [he]
  have hx := h.clm (.fst ..)
  have hp : Rate L.K (fun u => (y u).2) t _ v.2 := h.clm (.snd ..)
  refine ⟨hx.cont, ?_, hx.error.mono (by price), ?_⟩
  · evt [hp.cont] with hc
    exact contDiffAt_const.fun_smul hc
  · simp only [deriv_fun_const_smul_field, dil, ← smul_sub]
    dominance +defeq only [hl, hp.error]

variable (h : L.Rolling z t)
include h

private theorem residual :
    L.Controls L.m t (fun u => (z u).1) (fun u => L.r • (z u).2)
      (normalized (qwave L.g (L.c.grad q)) (dil L.r (z t))) :=
  control (h.toRate.mono (by price)) (h.ann.lo.mono (by price)) h.residual_lift

private theorem full_rate :
    Rate L.K (L.F ∘ z) t (-d-0.00005) (fderiv ℝ L.F (z t) (L.V (z t))) :=
  (h.toRate.map h.change_F).mono (by price)

private theorem full :
    L.Controls L.m t (fun u => (z u).1) (fun u => L.s • L.ζ (z u))
      (normalized (qwave L.g 0) (dil L.s (L.F (z t)))) := by
  refine control h.full_rate (h.zeta_lo.mono (by price)) ?_
  evt [h.full_lift, L.s_pos] with he hs
  exact he _ hs.ne'

private theorem branch {s : ℋ ℝ} (hp : Ev (0 < s*L.μ (z t))) :
    Ev (s • L.ζ (z t) =
      Ray.cov (L.g (z t).1) 0 (X.tail (s • L.ζ (z t)))) := by
  evt [hp, L.temporal (z t).1, h.null, L.conformal (z t).1, L.negative (z t).1]
    with hp ht hn hc hg
  apply Eq.symm
  refine Ray.cov_tail ht (by rw [hn, neg_zero]) ?_
  rw [hc, Mat.smul_mv, Mat.mv_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  unfold μ at hp
  exact mul_nonneg_of_nonpos_of_nonpos hg.le (by linarith only [hp])

omit h in
/-- From full to spatial velocity on the future branch. -/
private theorem reduce {p : X 4 → Wave.WP} {g : X 4 → Mat 4}
    (hg : ∀ x, Temporal (g x)) (hp : p = fun x => Wave.wpOf (g x))
    {x η : X 4} {t : ℝ} (hd : DifferentiableAt ℝ p x)
    (ht : x 0 = t) (hn : X.tail η ≠ 0) (hb : η = Ray.cov (g x) 0 (X.tail η)) :
    Ray.rhs g 0 t (spatial (x, η)) = spatial (Wave.hamVec p x η) := by
  let y := spatial (x, η)
  have e : Ray.event t y = x := by rw [← ht]; exact X.cons_tail x
  have ham : Wave.ham p true t = Ray.H g 0 t := hp ▸ funext fun u => (hg _).root_wpOf _
  have good : (p (Ray.event t y)).Good := hp ▸ (hg _).wpOf_good
  have el : Wave.liftCov p true t y = (x, η) := by
    rw [Wave.liftCov, e, Wave.cov, hp, (hg _).root_wpOf]
    exact Prod.ext rfl hb.symm
  rw [Ray.rhs, ← ham, Wave.hamil_eq (by rwa [e]) good hn, el]
  rfl

private theorem tail_ne {s : ℋ ℝ} (hs : Ev (s ≠ 0)) :
    Ev (X.tail (s • L.ζ (z t)) ≠ 0) := by
  change Ev (s • X.tail (L.ζ (z t)) ≠ 0)
  dominance [h.sheet.tail_lo]

private theorem spatial_control {s : ℋ ℝ} (hp : Ev (0 < s*L.μ (z t))) :
    L.Controls L.m t (fun u => X.tail (z u).1) (fun u => s • X.tail (L.ζ (z u)))
      (Ray.rhs L.g 0 t (spatial (dil s (L.F (z t))))) := by
  refine control (h.full_rate.clm spatial) h.sheet.tail_lo ?_
  have hs : Ev (s ≠ 0) := by dominance
  evt [L.w.temporal, L.w.principal, h.principal_diff, h.clock, h.tail_ne hs, h.branch hp,
    h.sheet.transport_push, hs] with hg hp hd ht hn hb push hs
  exact (reduce hg hp hd ht hn hb).trans (congrArg spatial (push s hs).1.symm)

end Rolling

variable (L)

private def leg (z : ℋ (ℝ → Phase)) (a b : ℋ ℝ) (σ : ℝ) : Leg α :=
  ⟨q, σ, a, b, (fun t => (z t).1), (fun t => L.r • (z t).2)⟩

variable {L} {a b : ℋ ℝ} {σ : ℝ}

private theorem Rolling.freeAt (h : L.Rolling z t) (hp : Ev (0 < σ*L.μ (z t))) :
    L.FreeAt L.m (L.leg z a b σ) t := by
  let l := L.leg z a b σ
  have ef [Cur] : l.full L.c = fun u => L.s • L.ζ (z u) :=
    funext fun _ => L.actual _
  have ey [Cur] : l.future L.c = fun u => spatial (dil (σ * L.s) (L.F (z u))) := by
    funext u
    rw [Leg.future, ef, X.tail_smul, smul_smul]; rfl
  have hs : Ev (0 < (σ * L.s) * L.μ (z t)) := by
    evt [hp, L.s_pos] with hp hs
    rw [mul_right_comm]
    exact mul_pos hp hs
  change L.FreeAt _ l _
  refine ⟨h.admissible, h.clock, ?_, ?_, ?_, h.residual, ?_, ?_⟩ <;> simp only [ef, ey]
  · exact Ev.forall_iff.mp h.null L.s
  · exact h.tail_ne (s := σ * L.s) (by dominance)
  · simp only [smul_smul]
    exact h.branch hs
  · exact h.full
  · exact h.spatial_control hs

private theorem select_sign {f : ℋ (ℝ → ℝ)}
    (hf : Ev (∀ t ∈ Set.Icc a b, ContinuousAt f t ∧ f t ≠ 0)) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ Ev (∀ t ∈ Set.Icc a b, 0 < σ * f t) := by
  have ha : Ev ((∀ t ∈ Set.Icc a b, 0 < f t) ∨ ∀ t ∈ Set.Icc a b, f t < 0) := by
    evt [hf]
    have hc : ContinuousOn f (Set.Icc a b) :=
      fun _ ht => (hf _ ht).1.continuousWithinAt
    exact isPreconnected_Icc.mapsTo_Ioi_or_Iio hc (fun _ ht => (hf _ ht).2)
  rcases Ev.or_iff.mp ha with h | h
  · exact ⟨1, .inl rfl, by simpa only [one_mul] using h⟩
  · exact ⟨-1, .inr rfl, by simpa only [neg_one_mul, neg_pos] using h⟩

/-- Apply the path criterion along a short rolling curve to near the
center. This improves frequency control at the first endpoint, and
establishes it precedes the maximal test. -/
theorem traveled (hab : Ev (a ≤ b)) (hs : Ev (b-a ≤ L.h * Real.log L.K.val))
    (h : ∀ t : ℋ ℝ, Ev (t ∈ Set.Icc a b) → L.Rolling z t)
    (he : L.Near (z b) L.o) :
    L.Earlier (z a) ∧ L.K.Lo (-1e-7) (z a).2 ∧ L.K.Bd 1e-7 (z a).2 := by
  -- Need a single sign for the whole leg.
  have hc : Ev (∀ t ∈ Set.Icc a b, ContinuousAt (L.μ ∘ z) t ∧ L.μ (z t) ≠ 0) := by
    refine Ev.forall_imp.mpr fun t ht => ?_
    have hr := h t ht
    evt [hr.cont, sym_diff hr.speed, hr.sheet.nonzero] with hc hd hn
    exact ⟨hd.continuousAt.comp hc.continuousAt, hn⟩
  obtain ⟨σ, hσ, hp⟩ := select_sign hc
  have hl : ordinary.Dom (b-a) (Real.log L.K.val) := by
    have hn : Ev (0 ≤ b-a) := hab.mono fun h => sub_nonneg.mpr h
    dominance only [hn, hs]
  have hr : L.Free L.m (L.leg z a b σ) :=
    ⟨hσ, hab, hl, fun t ht => (h t ht).freeAt (Ev.forall_imp.mp hp t ht)⟩
  constructor
  · exact ⟨(h a (hab.mono fun e => ⟨le_rfl, e⟩)).toZone,
      (Frame.Before.free hr).trans (L.earlier_center.near he).before⟩
  · obtain ⟨h₁, h₂⟩ := L.w.short _ hr hs
    dsimp only [Leg.start, Leg.stop, Leg.node, leg] at h₁ h₂
    have hf : L.K.Bd _ ((z b).2 - L.o.2) := he.snd
    have : L.K.Mag 0 (z b).2 := by dominance only [L.center_mag, hf, L.numbers]
    constructor <;> dominance only [this, h₁, h₂]

end Lens

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Purify
