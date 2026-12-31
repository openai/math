module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Purify.Base
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Action.FourthRaysSingle
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdFillRegion
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRims

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.Plugin
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthFarCriterion
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthFarSceneOK
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthEngineLowBand
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Action.FourthRaysActionAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Rims
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthChannelsTuned
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Climate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLowAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLowDamp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.RimAt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRimsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI

/-!
# Frame for applying purification

Through time T on `work 20` plus a thin collar, set up the geometry
and background wave operator for purification (`Purify.Base`).

* Two cores using fractions of the collar, with buffers.
* Outflow: show they are backward invariant even with leg errors.
* At the slow metric: carrier dichotomy and path criterion from Far.
* Action estimate: single symmetrizer using damping and polarized
  transport.

Leaves to set up the source terms (see `Source`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Purification

set_option autoImplicit false
noncomputable section

open scoped Dominance Price Tactic.Generic
open ER Far Purify
open scoped Accelerate FastAdditive

section Fixed
variable [Epoch]

@[expose] public section

abbrev freq : ℝ := Epoch.big 500000
abbrev norms [Cur] := Region.interior.norms
abbrev geom [Cur] := tensor g0

/-! ## Domain

Fraction c of collar (in time and space). Core is union through
all c below a fixed threshold (allow negative c too).
-/

def width : ℋ ℝ := K.val ^ (-0.0005 : ℝ)

def level (c : ℝ) : ℋ ℝ := 20 + c * width

def box (T : ℋ ℝ) (c : ℝ) : ℋ (Set (X 4)) :=
  {x | x ∈ work (level c) ∧ x 0 ≤ T - 1 + c}

abbrev collar := workV (20 + width)

abbrev reach (T : ℋ ℝ) : View K (X 4) := View.of K (box T 1)

def limit : Test → ℝ
  | .coarse => 0.8
  | .fine => 0.4

/-- One-scale frame through time T, for a fixed field. -/
def frame (T : ℋ ℝ) (u : ℋ TenF) : Frame Charge IdS where
  toGame := ⟨K, carrier, geom, box T 1, freq⟩
  core m x := ∃ c : ℝ, c < limit m ∧ Ev (x ∈ box T c)
  buffer m := box T (limit m)
  δ := eps0
  P := frozenStar.eWave g0
  Q := Action.single K .red g0 norms
  u := toC u

end

variable {T : ℋ ℝ} {u : ℋ TenF}

section
omit [Epoch]

lemma width_pos [Cur] : 0 < width := Real.rpow_pos_of_pos K.pos _

lemma width_mag : K.Mag (-0.0005) width := K.pow_mag _

lemma level_bw (c : ℝ) : Ev (level c ∈ Set.Icc 19 21) := by
  have h : Ev (|c * width| ≤ 1) := by dominance only [width_mag]
  evt [h]
  unfold level
  constructor <;> price

lemma level_ok (c : ℝ) : Ev (level c ∈ levels) :=
  (level_bw c).mono fun h => ⟨(by norm_num : (0.1 : ℝ) ≤ 19).trans h.1,
    h.2.trans (by norm_num)⟩

end

public lemma reach_sub : (reach T).Sub collar := by
  apply View.of_sub
  evt []
  exact fun x hx => by simpa only [level, one_mul] using hx.1

variable (R : Rims)
include R

public lemma to_collar : (workV 20).Sub collar :=
  R.work_sub_ev (Ev.all (le_add_of_nonneg_right width_pos.le))

public lemma reach_work {c : ℝ} (hc : 21 ≤ c) : (reach T).Sub (workV c) :=
  fun x hx => R.work_sub_ev ((level_bw 1).mono fun h => h.2.trans hc)
    x (Ev.mono hx (fun h => h.1))

lemma rim_const : ∃ C : ℝ, 0 < C ∧ Ev (RimAt C) := by
  obtain ⟨C, h⟩ := R.point
  exact ⟨C, zero_lt_one.trans_le (Ev.const_iff.mp (h.mono fun h => h.one_le)), h⟩

lemma room {c d : ℝ} {x y : ℋ (X 4)} (h : Ev (x ∈ box T c))
    (hxy : K.Bd (-0.001) (y - x)) (hcd : c < d) :
    Ev (y ∈ box T d) := by
  obtain ⟨C, n, hC⟩ := rim_const R
  have hdc : 0 < d-c := sub_pos.mpr hcd
  have hr : Ev (‖y-x‖ ≤ (d-c) * width * rimDelta / C) := by
    dominance only [hxy, width_mag, Ev.all width_pos, R.deltaMag, R.deltaPos, hdc, n]
  have hs : Ev (‖y-x‖ ≤ d-c) := by dominance only [hxy, hdc]
  evt [h, hr, hs, hC, level_ok c, level_ok d] with h hr hs hC hc hd
  have hl : level c < level d :=
    add_lt_add_right (mul_lt_mul_of_pos_right hcd width_pos) _
  constructor
  · apply interior_subset ((hC.work _ hc).margin _ hd hl x h.1 _)
    rw [Metric.mem_closedBall, dist_eq_norm]
    simpa only [level, add_sub_add_left_eq_sub, ← sub_mul] using hr
  · have he : y 0 - x 0 ≤ d-c :=
      (le_abs_self _).trans ((norm_le_pi_norm (y-x) 0).trans hs)
    price! only [he, h.2]

/-! ## Outflow

Above any working level, `radial` along a leg has positive derivative.
This uses the closeness of the metric to the stationary reference:
strict sign along the forward null vector by outflow margin, then
the leg velocity error is harmless. -/

variable [LowBook]

-- Outflow closeness

lemma near_station (C : ℝ) (hc : 0 < C) (x : ℋ (X 4)) (hx : (reach T).has x) :
    Ev (dist (geom x) (station.G .inner x) ≤ rimDelta / C) := by
  simp only [dist_eq_norm, geom]
  dominance only [LowBook.tensor_close x (reach_work R (by norm_num) x hx).1, hc,
    R.deltaMag, R.deltaPos, a_pos]

omit R in
lemma ham : Ev (∀ x ξ, Action.v g0 x ξ = normalized (qwave geom 0) (x, ξ)) := by
  evt [LowBook.temporal, LowBook.smooth] with ht hs
  intro x ξ
  unfold normalized qwave
  simp only [Pi.zero_apply, add_zero]
  exact Action.v_eq_hamil ((hs x trivial).lower le_top) (ht x) ξ

section
omit R [LowBook]

lemma unit [Cur] {x ξ : X 4} (hc : Action.Cone (g0 x) ξ) : (Action.v g0 x ξ).1 0 = 1 :=
  inv_mul_cancel₀ hc.time_ne

lemma future [Cur] {x ξ : X 4} (hc : Action.Cone (g0 x) ξ) :
    Future (geom x) dtCov (Action.v g0 x ξ).1 := by
  refine ⟨?_, by rw [dtCov_dot, unit hc]; exact zero_le_one⟩
  obtain ⟨ht, hn, _⟩ := Action.cone_iff.mp hc
  simp only [Action.v, Prod.smul_fst, Mat.bil_smul_left, Mat.bil_smul_right]
  have eq : Raw.mv (invTen (g0 x)) ξ = Mat.mv (Mat.inv (unpack (g0 x))) ξ := by
    rw [← invTen_unpack]; rfl
  rw [geom, tensor, eq, ht.isMetric.bil_inv_mv, hn, smul_zero, smul_zero]

lemma rise [Cur] {C t : ℝ} (rim : RimAt C)
    {x : ℝ → X 4} {ξ : X 4} (hc : Action.Cone (g0 (x t)) ξ)
    (hv : C * ‖deriv x t - (Action.v g0 (x t) ξ).1‖ < 0.1 * rimDelta / C)
    (hn : dist (geom (x t)) (station.G .inner (x t)) ≤ rimDelta / C)
    (hx : CAt 1 x t) (mem : x t ∈ Cyl.tube 1) (hr : 0.1 * rimDelta ≤ radial (x t)) :
    0 < deriv (radial ∘ x) t := by
  let v := (Action.v g0 (x t) ξ).1
  let D := fderiv ℝ radial (x t)
  have hd : HasDerivAt (radial ∘ x) (D (deriv x t)) t :=
    ((rim.reg _ trivial).diff le_top).hasFDerivAt.comp_hasDerivAt t hx.diff1.hasDerivAt
  have hc0 : 0 ≤ C := zero_le_one.trans rim.one_le
  have hvd : 0.1 * rimDelta / C ≤ D v :=
    (div_le_div_of_nonneg_right hr hc0).trans
      (rim.speed _ mem hr _ hn hc.temporal v (unit hc) (future hc))
  have hD : ‖D‖ ≤ C :=
    norm_fderiv_le_of_lipschitz ℝ (C := ⟨C, hc0⟩) (LipschitzWith.of_dist_le_mul rim.lip)
  have he : ‖D (deriv x t) - D v‖ < D v := by
    rw [← map_sub]
    exact (D.le_of_opNorm_le hD _).trans_lt (hv.trans_le hvd)
  rw [hd.deriv]
  price only [he]

end

lemma back {m : Test} {L : Purify.Leg Charge} {c : ℝ}
    (h : (frame T u).Free m L) (hb : Ev (L.x L.b ∈ box T c)) :
    Ev (L.x L.a ∈ box T c) := by
  obtain ⟨C, hp, hC⟩ := rim_const R
  have he : Ev (∀ t ∈ Set.Icc L.a L.b,
      L.x t 0 = t ∧ ContinuousAt L.x t ∧
      (0.1 * rimDelta ≤ radial (L.x t) → 0 < deriv (radial ∘ L.x) t)) := by
    refine Ev.forall_imp.mpr fun t ht => ?_
    have hv := h.valid t ht
    have hx : (reach T).has (L.x t) := hv.ok.inside
    let ξ : ℋ (X 4) := L.full carrier t
    let v : ℋ (X 4) := (normalized (qwave geom 0) (L.x t, ξ)).1
    have hc : K.Bd (-m.d) (deriv L.x t - v) := hv.full.vel
    have hd : 0 < m.d := by cases m <;> norm_num [Test.d]
    have he : Ev (C * ‖deriv L.x t - v‖ < 0.1 * rimDelta / C) := by
      have hn : (0:ℝ) < 0.1 := by norm_num
      dominance only [hc, hp, R.deltaPos, R.deltaMag, hd, hn]
    have hn := near_station R C hp _ hx
    change Ev (_ ∈ box T 1) at hx
    evt [hx, hv.time, hv.full.c_x, hv.ne, hv.null, LowBook.temporal, hC, he, hn, ham]
      with hx ht hc ne null tem rim he hn ha
    have cone : Action.Cone (g0 (L.x t)) ξ := by
      refine Action.cone_iff.mpr ⟨tem _, null, fun eq => ne ?_⟩
      change L.sign • X.tail ξ = 0
      rw [eq, X.tail_zero, smul_zero]
    exact ⟨ht, hc.continuousAt, rise rim cone (ha _ _ ▸ he) hn hc hx.1.1⟩
  evt [he, hb, h.le, level_ok c, hC] with he hb hab hc rim
  refine ⟨rim.upstream hc hab hb.1 (fun t ht => ⟨(he t ht).2.1,
    fun _ eq => (he t ht).2.2 ((mul_le_mul_of_nonneg_right hc.1 rim.delta.le).trans eq.ge)⟩), ?_⟩
  exact (he _ ⟨le_rfl, hab⟩).1.le.trans (hab.trans ((he _ ⟨hab, le_rfl⟩).1.ge.trans hb.2))

end Fixed

/-! ## Epoch results -/

public lemma scene : Usually (∀ T u, (frame T u).Scene) := by
  generic ep =>
    have : Ladder := demand% ladder
    have : LowBook := demand% lowBook
    have R := demand% rims
    intro T u
    have hd : Ev (box T 1 ⊆ work 30) :=
      Ev.forall_imp.mpr fun x hx => (reach_work R (by norm_num) x hx).1
    refine {
      stable := ?_
      sub := ?_
      margin := ?_
      nest := ?_
      back := ?_
      tail := ?_
      freq := by change 2 ≤ freq; price only
      tiny := by change eps0 ≤ _; price only
      carrier := (demand% carrierOK) _
      dichotomy := ?_
      path := (demand% pathCriterion) _ hd _
    }
    · rintro m x y ⟨c, hl, hx⟩ hxy
      obtain ⟨d, hcd, hdl⟩ := exists_between hl
      exact ⟨d, hdl, room R hx hxy hcd⟩
    · rintro m x ⟨c, hl, hx⟩
      exact room R hx (by simp only [sub_self]; exact .zero) hl
    · exact fun {m x y} hx hxy => room R hx hxy (by cases m <;> norm_num [limit])
    · exact fun hx => ⟨limit .fine, by norm_num [limit], hx⟩
    · rintro m L h ⟨c, hl, hx⟩
      exact ⟨c, hl, back R h hx⟩
    · intro x hx
      change Ev (_ ∈ box T 1) at hx
      change K.Bd _ _
      refine Scale.Bd.of_le (hx.mono fun h => ?_)
      rw [Real.rpow_zero]
      exact le_trans (norm_le_len _) h.1.1
    · intro q
      exact ((demand% grad_dichotomy) q).imp
        (fun he x hx => he x (reach_work R (by norm_num) x hx).1)
        (fun he x hx => he x (reach_work R (by norm_num) x hx).1)

public lemma geometry : Usually (∀ T u, (frame T u).Geometry) := by
  generic ep =>
    have : Ladder := demand% ladder
    have : LowBook := demand% lowBook
    have R := demand% rims
    have wave := demand% Inp.vreg_eCoeff.jetZero (ε := 1e-10) (by norm_num)
    intro T u
    exact {
      principal := Ev.all rfl
      wave := (wave.restrict (reach_work R (by norm_num))).mono
        (Nat.zero_le _) (by price only) le_rfl
      metric := by
        change (reach T).Band _ _ _ geom
        have hh := (LowBook.cap.restrict (show (reach T).Sub _ from View.of_sub_all)).widen
          (by price only : z ≤ 1e-10)
        exact .pi (fun i => .pi (fun j => hh.eval _))
      temporal := LowBook.temporal
      size := LowBook.size
    }

/-- Transfer single action estimate. In this setup the rate
`Action.scaleRate` equals 1, giving the constant 4. -/
public lemma action : Usually (∀ T u, (frame T u).Action) := by
  generic ep =>
    have : Ladder := demand% ladder
    have : LowBook := demand% lowBook
    have R := demand% rims
    have temp := (demand% Fill.climate).temper .interior
    have damp := demand% low_damped
    have fir := demand% tunedFIR
    intro T u
    refine ⟨Ev.all (fun p => Action.transpose_single ..), ?_⟩
    intro x ξ hx hn hu hl
    change Ev (_ ∈ box T 1) at hx
    change Ev ((geom x).inv.bil ξ ξ = 0) at hn
    have hc : Ev (Action.Cone (g0 x) ξ) := by
      evt [hn, LowBook.temporal, hl.ne_zero] with hn ht hl
      exact Action.cone_iff.mpr ⟨ht _, hn, hl⟩
    have hd : Ev (frozenStar.Damped g0 norms x) := by
      have hw : Ev (x ∈ work 55) := (reach_work R (by norm_num) _ hx).1
      evt [hw, damp] with hw hd
      exact (hd x hw).2
    have ht : Ev (x ∈ Cyl.tube 1) := hx.mono fun h => h.1.1
    have hs := temp.norms.low x
    have hb : ∃ A : ℝ, Ev (Action.conditioning (g0 x) (norms x) ≤ A) := by
      obtain ⟨c, hc⟩ := hs.val
      obtain ⟨d, hd⟩ := temp.inv
      obtain ⟨e, he⟩ := LowBook.size
      refine ⟨e+c+d+d, ?_⟩
      evt [hc, hd, he, ht]
      specialize hd x ht
      simp only [abs_one, mul_one] at hc
      exact add_le_add (add_le_add (add_le_add (he x) hc) hd.1) hd.2
    obtain ⟨hQ, hA⟩ := Action.single_good K .red g0 frozenStar norms x ξ
      ((LowBook.sym x).cost (fun i => by dominance only))
      ((Gauge.Sym.of_ordinary hs).cost (fun i => by dominance only))
      (fir.a.uc x ht 0 le_top) ((fir.a.bd.of_val x ht).mono (by norm_num))
      hc hu hl hd hb
    refine ⟨hQ, ?_⟩
    evt [ham, fir.now, hc, hA] with hg hf hc hA
    have hz : Action.scaleRate frozenStar g0 x ξ = 1 := by
      rw [Action.scaleRate, hf.z, neg_dotProduct, neg_neg]
      rw [dtCov_dot, unit hc]
    rw [hz, show (2:ℝ) * (1+1) = 4 by norm_num, hg] at hA
    exact hA

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Purification
