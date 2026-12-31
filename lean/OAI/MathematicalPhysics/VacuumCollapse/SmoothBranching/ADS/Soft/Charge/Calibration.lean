module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Charge.Quadratic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsJacCompass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsChargeDuet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.BlueGram
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Comb

/-!
# Calibration and stability of the quadratic form

Use free realizations of curvature modes (in connection variables),
with the symplectic calibration already available on these realizations.
We evaluate the symmetric part of the quadratic form via the compact
Lie action and the integration by parts formula.

For perturbations we give an estimate requiring only a weak control
of the curvature error and essentially no control on the connection
variable.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Charge

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix PolyFamily

open Set
open Filter hiding map₂
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Action
open MeasureTheory
open scoped Real

open Action.Internal
open Ultra KV ADS.Wave CEFE.Wave Wave.WStable
open scoped InnerProductSpace FastInstances.Euclidean

def scale : ℝ := (6 * bias)⁻¹

lemma scale_pos : 0 < scale := inv_pos.mpr (mul_pos (by norm_num) bias_pos)

lemma scale_ne : scale ≠ 0 := scale_pos.ne'

def value (t : ℝ) (x) (v) := 2 / 3 * beta t x v v

def probePair (t : ℝ) (x) (v w) := 2 / 3 * (beta t x v w + beta t x w v)

def compact (a : ℝ) (b : V 3) : ChargeVec := (a, b, 0, 0)

variable {p : ESU}

lemma compactLie_roll (a b r p) :
    compactLie a b r p = roll (compact a b) r p := by
  have s (X) (F : TB) : -(map₂ X.br F) = on₂ X F := by
    exact Prod.ext (funext fun i => (br_skew ..).symm) (funext fun i => (br_skew ..).symm)
  rw [compactLie, sub_eq_add_neg, s]
  unfold roll D₁ tap touch compact
  rfl

lemma half_of : ESU.half ⊆ iSlab univ := fun _ h => ⟨trivial, h⟩

lemma roll_congr [GeoExterior] {a b : ESU → TB} (h : EqOn a b ESU.half)
    (hp : 0 < ESU.z p) (x) : roll x a p = roll x b p := by
  have e : a =ᶠ[𝓝 p] b := ((ESU.cm_z (k := 1)).continuous.continuousAt.eventually (lt_mem_nhds hp)).mono
    (fun _ hz => h hz.le)
  have f : tap x a =ᶠ[𝓝 p] tap x b := e.mono fun _ => congrArg _
  rw [roll, roll, D₁, connDiff, connDiff, GeoExterior.Ed₁_congr f, f.self_of_nhds, e.self_of_nhds]

lemma roll_extend [TractorAPI] [GeoExterior] {f g f' g' : ESU → TB}
    (hf : Reg univ f) (hg : Reg univ g)
    (ef : EqOn f f' ESU.half) (eg : EqOn g g' ESU.half)
    {a : ℝ} {b : V 3}
    (he : ∀ p, 0 < ESU.z p → compactLie a b g' p = f' p) (t) :
    EqOn f (roll (compact a b) g) (slice t) := by
  refine (EqOn.of_subset_closure ?_ (hf.cont.mono half_of)
    ((hg.roll (compact a b)).cont.mono half_of) (show ESU.phys ⊆ ESU.half from fun _ hp => (show 0 ≤ ESU.z _ from le_of_lt hp))
    (subset_of_eq SlabLaw.closure_phys.symm)).mono (fun _ hp => hp.2)
  intro p hp
  rw [roll_congr eg hp, ← compactLie_roll, he p hp, ef (show 0 ≤ ESU.z _ from le_of_lt hp)]

section Realizations

variable [Request] [Design]

structure Plays [Moment] (x : Tune) (v : ESU → Phase) : Prop where
  plain : Plain univ v
  field : ∀ p ∈ ESU.half, (v p).F = eyeMix x p
  even : Tune.inv x = x → ∀ p ∈ ESU.half, pullPhase .inversion v p = v p

namespace Plays
variable [Moment] {x : Tune} {v : ESU → Phase}

lemma slice (h : Plays x v) (t) : Plain {t} v := h.plain.mono (subset_univ _)

lemma sealP (h : Plays x v) : EqOn (D₁ (aOf v)) (eyeP x) ESU.half := by
  intro p hp
  rw [(plain_seal h.plain (half_of hp)).1, fOf, h.field p hp, sealP_eq]
  rfl

lemma sealB (h : Plays x v) : EqOn (bOf v) (eyeB x) ESU.half := by
  intro p hp
  rw [(plain_seal h.plain (half_of hp)).2, fOf, h.field p hp, sealB_eq]
  rfl

lemma boost [TractorAPI] [PairingAPI] (h : Plays x v) (hx : Tune.inv x = x) (t a b) :
    value t (.boost a b) v = 0 := by
  have r := legReg (h.slice t).1
  have e : EqOn (pullPhase .inversion v) v (Charge.slice t) := fun p hp => h.even hx p hp.2
  have k := beta_theta (.boost a b) e e
  have n : theta (.boost a b) = -(.boost a b : ChargeVec) := by simp [theta, ChargeVec.boost]
  rw [n, (beta_lin r r).map_neg] at k
  rw [value, neg_eq_self.mp k, mul_zero]

end Plays

/-- Public output: realizations and charge evaluation on free fields. -/
structure Calibration [Moment] : Prop where
  play (x : Tune) : ∃ v, Plays x v
  probe {x y v w} (hx : Tune.real x) (hy : Tune.real y)
    (hv : Plays x v) (hw : Plays y w) (t a b) :
    probePair t (compact a b) v w =
      (-2 * scale) * (⟪Tune.cardLie a b x, Tune.J y⟫_ℂ).re

lemma Calibration.value [Moment] (h : Calibration) {x v} (hx : Tune.real x) (hv : Plays x v)
    (t a b) : value t (compact a b) v = scale * WGeo.blue x a b := by
  have k := h.probe hx hx hv hv t a b
  rw [probePair, ← inner_conj_symm, Tune.J_inner, Complex.conj_re, Complex.neg_re] at k
  rw [Charge.value, WGeo.blue]
  linear_combination k / 2

variable [Scene] [SecMetric] [Compass]

lemma play [Moment] (x : Tune) : ∃ v, Plays x v :=
  (Compass.realize x).imp fun _ h => ⟨h.1, h.2.1, h.2.2⟩

theorem calibration [Duet] [TractorAPI] [PairingAPI] [GeoExterior] [GeoCart] [EulerLagrangeAPI] :
    Ev Calibration := by
  filter_upwards [Duet.symplectic] with i d
  refine ⟨play, ?_⟩
  intro x y v w hx hy hv hw t a b
  obtain ⟨u, hu⟩ := play (Tune.cardLie a b x)
  have e := ward hv.plain (hw.slice t) (hu.slice t) (compact a b)
    (roll_extend (legA hu.plain.1).d₁ (legA hv.plain.1).d₁ hu.sealP hv.sealP
      (fun _ => Compass.lie_P x a b) t)
    (roll_extend (legB hu.plain.1) (legB hv.plain.1) hu.sealB hv.sealB
      (fun _ => Compass.lie_B x a b) t)
  rw [probePair, ← d _ _ (hx.cardLie a b) hy t u w (hu.slice t) (hw.slice t)
      (fun p hp => hu.field p hp.2) (fun p hp => hw.field p hp.2), e]
  unfold scale
  field_simp [bias_ne]
  ring

end Realizations

/-! ## Stability -/

section
variable {E : Type} [NormedAddCommGroup E] {f g : ESU → E} {t : ℝ}

lemma north_congr (h : EqOn f g (slice t)) : northL2 t f = northL2 t g := by
  refine congrArg Real.sqrt (integral_congr_ae (aeH.mono fun q hq => ?_))
  dsimp
  rw [h (on_slice hq)]

lemma north_bound {C : ℝ} (hc : 0 ≤ C) (hf : ∀ p ∈ slice t, ‖f p‖ ≤ C) :
    northL2 t f ≤ C * northL2 t (fun _ => (1:ℝ)) := by
  refine north_le hc continuousOn_const fun p hp => ?_
  simpa using hf p hp

lemma north_const (c : ℝ) : northL2 t (fun _ => c) = northL2 0 (fun _ => c) := rfl

end

theorem beta_compare [GeoExterior] [GeoCart] [PairingAPI] [EulerLagrangeAPI] [TractorAPI] :
    ∃ C : ℝ, 0 < C ∧ ∀ {t v w v' w'}, Paper {t} v → Paper {t} w →
      Plain {t} v' → Plain {t} w' → ∀ x,
      |beta t x v w - beta t x v' w'| ≤ C * ‖x‖ *
        ((northL2 t (fOf w) + northL2 t (errA w)) * northL2 t (fOf (v-v')) +
          northL2 t (aOf w) * northL2 t (errB v) +
          (northL2 t (fOf (w-w')) + northL2 t (errA w)) * northL2 t (fOf v')) := by
  obtain ⟨C, c, h⟩ := beta_bound
  refine ⟨C, c, fun {t v w v' w'} hv hw hv' hw' x => ?_⟩
  have pv := plain_paper hv'
  have pw := plain_paper hw'
  have e : northL2 t (errB (v-v')) = northL2 t (errB v) := by
    refine north_congr fun p hp => ?_
    rw [errB_sub hv.reg pv.reg hp, plain_errB hv' hp, sub_zero]
  have f : northL2 t (errA (w-w')) = northL2 t (errA w) := by
    refine north_congr fun p hp => ?_
    rw [errA_sub hw.reg pw.reg hp, plain_errA hw' hp, sub_zero]
  have g : northL2 t (errB v') = 0 := north_zero fun _ => plain_errB hv'

  apply (abs_sub_le _ (beta t x v' w) _).trans
  rw [← beta_sub_left hv.reg pv.reg hw.reg, ← beta_sub_right pv.reg hw.reg pw.reg]
  refine (add_le_add (h (hv.sub pv) hw x) (h pv (hw.sub pw) x)).trans ?_
  rw [loss, loss, e, f, g, mul_zero, add_zero, ← mul_add]

def flaw (v p) := (errA v p, errB v p)

def flawOf (x y : Phase) :=
  (-(2:ℝ)⁻¹ • w11 TAlg.br x.a y.a, -w12 TAlg.br x.a y.b)

lemma flaw_bil : IsBilinearMap ℝ flawOf := by unfold flawOf; poly_fam

def flawL := bil flaw_bil

variable {I : Set ℝ} {v w : ESU → Phase} [GeoExterior]

lemma flaw_sub (h : Reg I v) (k : Reg I w) (hp : p ∈ iSlab I) :
    flaw (v-w) p = flaw v p - flaw w p :=
  Prod.ext (errA_sub h k hp) (errB_sub h k hp)

lemma flaw_smul (h : Reg I v) (hp : p ∈ iSlab I) (c : ℝ) :
    flaw (c • v) p = c • flaw v p :=
  Prod.ext (errA_smul h hp _) (errB_smul h hp _)

lemma Actual.flaw_eq [PairingAPI] (h : Actual I v) (hp : p ∈ iSlab I) :
    flaw v p = flawL (v p) (v p) := by
  have a := eq_neg_of_add_eq_zero_left (h.liveA hp)
  rw [tSquare_eq, ← neg_smul] at a
  exact Prod.ext a (eq_neg_of_add_eq_zero_left (h.liveB p hp))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Charge
