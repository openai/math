module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Pel.Core
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthPelMask
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorLaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRaySymbol -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPelInstall -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Pel.Bounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamReach -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamFoundationAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct.ThirdLensDuctUse -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.PullFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric

-- internal

/-!
# Installed elliptic division estimates (Beam.1)

Combines cutoff bounds with the foundation reduced operator. See also
the generic API (Bounds etc.) for further statements on `Ready` views.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open scoped Accelerate

open Fifth ER

variable [Epoch]

theorem elQ_eq [Cur] (x : X 4) :
    elQ x = (wp (g0 x)).ell := /-impl-/ by
  rfl

namespace Cell
open scoped Dominance EvRW Price VDom

/-- A subview (possibly with new weight) of a cell, closed under
reach for elliptic division. Use caps at least `r`. No need to be a
full view supporting wave evolution or retarded transport: a weaker
test (subview, stability on balls) suffices. -/
structure WeakView (r : ℝ) (c : ℋ Cell) (d : View K (X 4)) : Prop where
  lo : 1.04 * z ≤ r
  hi : r ≤ e / 2
  sub {x : ℋ (X 4)} (_ : d.has x) : (view c).has x
  ball {x y : ℋ (X 4)} (_ : d.has x) (_ : K.Bd (-r) (y - x)) :
    d.has y ∧ K.g.Dom (d.w y) (d.w x)

variable [BeamOK]

theorem elView (c : ℋ Cell) : WeakView (1.04*z) c (view c) := /-impl-/ by
  have : Ladder := inferInstance
  exact ⟨le_rfl, by price, fun hx => hx, fun hx hy => ⟨view_ball hx (hy.mono (by price)), .refl⟩⟩

variable {c : ℋ Cell} {d : View K (X 4)}

theorem elQ_band (c : ℋ Cell) :
    (view c).Band 0 z 0 elQ := /-impl-/ by
  exact principal_band c

-- begin internal

omit [Epoch] [BeamOK] in
private lemma unit_times {L A B : ℋ ℝ} (hl : K.Mag 0 L) (he : Ev (A = -(L * L) * B)) :
    K.Lo 0 A ↔ K.Lo 0 B := by
  evrw [he]
  constructor <;> intro h <;> dominance only [h, hl]

-- end internal

/-- Transfer normalized ellipticity between operator and metric. -/
theorem elQ_symbol {x : ℋ (X 4)} (hx : (view c).has x) (ξ : ℋ (X 4)) :
    K.Lo 0 ((elQ x).bil ξ ξ / ‖ξ‖ ^ 2) ↔
    K.Lo 0 ((tensor g0 x).inv.bil ξ ξ / ‖ξ‖ ^ 2) := /-impl-/ by
  obtain ⟨p, hp, hx⟩ := hx
  have hi := hx.inside hp
  have hs := (clear hp).sound hi.here
  have hg : K.g.Adm (tensor g0 x) := by
    evrw [← hi.eq]
    exact ⟨hs.works.mono fun h => h.temporal, by vdom [hs.temporal]⟩
  have hm : K.Mag 0 (tensor g0 x).lapse := by vdom [hg.lapse, hg.lo_lapse]
  refine unit_times hm ?_
  evt [hg.temporal] with ht
  rw [elQ_eq]
  change ((Wave.wpOf (tensor g0 x)).ell).bil _ _ / _ = _
  rw [ht.ell_wpOf, Mat.smul_bil, smul_eq_mul, mul_div_assoc, ht.inv_zero, inv_neg, inv_inv, sq]

variable {r : ℝ}

theorem WeakView.weak (h : WeakView r c d) : Pel.Ready r d elQ c.elMask := /-impl-/ by
  have hs : d.bare.Sub (view c) := fun _ hx => ⟨h.sub hx, .refl⟩
  exact ⟨h.lo, h.hi, fun hx hy => h.ball hx hy,
    (elQ_band c).restrict hs, (elMask_band c).restrict hs⟩

/-- Full cell view is usable, including for wavefront and moving estimates. -/
theorem elReady (c : ℋ Cell) : Pel.Ready (1.04*z) (view c) elQ c.elMask := /-impl-/
  (elView c).weak

-- begin internal

omit [Epoch] [BeamOK] in
private lemma lower_piece {v : ℋ (X 4 → Ten ℂ)} {g : ℋ (X 4 → Wave.Coeff IdS)}
    {f m n : ℝ} (hg : d.bare.Band 0 f m g) (hv : d.Band 0 f n v)
    (hp : ∀ i, d.Band 0 f n (pd i v)) :
    d.Band 0 f (m+n) (fun x => (g x).lower (Wave.jet v (pd 0 v) x)) := by
  have hj (k) : d.Band 0 f n (fun x => Wave.jet v (pd 0 v) x k) := by
    cases k with
    | none => exact hv
    | some i =>
      cases i using Fin.cases with
      | zero => exact hp 0
      | succ j => exact hp j.succ
  exact View.Band.pi fun i => View.Band.sum _ fun k _ => View.Band.sum _ fun j _ =>
    ((hj k).eval j).smul_left (((hg.snd.eval k).eval i).eval j)

omit [BeamOK] in
private lemma principal_lower [Cur] (v : X 4 → Ten ℂ) (x : X 4)
    (hv : CAt 2 v x) :
    pds [0, 0] v x - (frozenStar.eWave g0 x).acc v x =
      Pel.top elQ v x - (frozenStar.eWave g0 x).lower (Wave.jet v (pd 0 v) x) := by
  rw [Wave.Coeff.acc, Wave.Coeff.vel, ← sub_sub]
  congr 1
  exact Wave.WP.acc_eq_trace _ hv

-- end internal

/-- Gain `0.49*e` on the defect of division, including lower-order terms.
Thus we can treat this defect by feedback. -/
theorem WeakView.defect (h : WeakView r c d) {u : ℋ (X 4 → Ten ℂ)}
    {f b : ℝ} (hf : r ≤ f) (hu : d.Band 0 f b u) :
    d.Band 0 f (b - 0.49 * e)
      ((fun x => pds [0, 0] (c.elPi .W u) x -
        (frozenStar.eWave g0 x).acc (c.elPi .W u) x) - c.elPi .S u) := /-impl-/ by
  have : Ladder := inferInstance
  have hs : d.bare.Sub (view c) := fun _ hx => ⟨h.sub hx, .refl⟩
  have hg := ((wave_band c).restrict hs).mono le_rfl
    (by price [hf, h.lo] : z ≤ f) le_rfl
  have hv : d.Band 0 f (b-0.5*e) (c.elPi .W u) :=
    (h.weak.pi_gain hf hu).mono le_rfl le_rfl (by price)
  have hlo := lower_piece hg hv (h.weak.pi_pd hf hu)
  refine (((h.weak.pi_defect hf hu).mono le_rfl le_rfl
    (by price : b - 0.5 * e ≤ b - 0.49 * e)).sub
    (hlo.mono le_rfl le_rfl (by price))).germ fun x hx => ?_
  evt [hv.uc x hx 2 le_top] with hc
  filter_upwards [CAt.ev_nat hc] with y hy
  simp only [Pi.sub_apply, principal_lower _ _ hy]
  exact sub_right_comm _ _ _

end Cell

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
