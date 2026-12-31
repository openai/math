module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.StitchingEquations
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Sail
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Stitch.CrossingConstructionForBothTypes
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.BoxCoordinateEstimates
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.Hyperfinite.Basic
import OAI.Analysis.AsymptoticField.Matrix
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.Ultrametric


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.Tip

open Analysis.AsymptoticField Set Metric Function

/-!
## Regular crossing

Relative map is the endpoint near-identity displacement conjugated
by Q, the nominal step map. This retains sharp Lipschitz control on
displacements and allows a quadratic-accuracy tangent expansion.
-/

namespace Stitch
open Step
open Hyper (hsucc_le le_hsucc)

variable [Scale] [Params]

/-- Geometry of the step indexed by i. -/
private structure Edge (c : Course) (i : Hyper ℕ) : Prop where
  good : c.Good
  idx : i < c.n

namespace Edge

variable {c : Course} {i : Hyper ℕ}
local notation "j" => (i + 1)
local notation "Q" => c.g.f i j
local notation "P" => c.g.back i j

private theorem maps (h : Edge c i) : c.g.Maps i j :=
  h.good.seg.maps (Hyper.le_hsucc _) (Hyper.hsucc_le h.idx)

private theorem bend (h : Edge c i) : Bend 1 1 Q :=
  unit_bend h.maps.reg (h.good.seg.step h.idx).jet_f

private theorem back (h : Edge c i) : Bend 1 1 P :=
  unit_bend h.maps.regular_back (h.good.seg.step h.idx).jet_back

private theorem clip (h : Edge c i) (x) : (c.s j).clip x ≤ (c.s i).clip (P x) := by
  have gap b : ‖x 2 - guideZ b‖ ≤ ‖P x 2 - guideZ b‖ := by
    let y := mk3 (hor (P x)) (guideZ b)
    have hyp : Q y 2 = guideZ b := (h.maps.plane _ _).mpr rfl
    have k := (norm_le_pi_norm _ 2).trans (h.bend.lip.one (P x) y)
    rw [Pi.sub_apply, h.maps.right, hyp, norm_asymptoticVector3] at k
    simpa [y] using k
  have kl : ‖K x‖ ≤ ‖K (P x)‖ := by
    rw [norm_K_gap x true, norm_K_gap (P x) true]
    gcongr <;> apply gap
  exact min_le_min (max_le_max kl (h.good.m_next h.idx).le) le_rfl

variable {R : ℝ} {Y : AsymptoticVector3 → AsymptoticVector3}

private theorem disp (h : Edge c i) (Y) :
    surge c i Y - id = (Q ∘ (id + Y) - Q) ∘ P := by
  funext x
  rw [comp_apply, Pi.sub_apply, Pi.sub_apply, h.maps.right]
  rfl

/-- The relative map after a regular step has frame bounds in the next shape. -/
private theorem sway (h : Edge c i) (hy : Sway (c.s i) R (id + Y)) :
    Sway (c.s j) R (surge c i Y) where
  good := h.good.node (Hyper.hsucc_le h.idx)
  pace := hy.pace
  near := by
    refine ⟨size_lt, ?_⟩
    rw [h.disp]
    simpa only [div_one, mul_one] using
      (h.bend.shift (Real.exp_pos _) size_lt hy.soft).comp h.back.lip
  equiv :=
    Equivariant.comp h.maps.equiv
      (hy.equiv.comp (Equivariant.backward h.maps.equiv h.maps.left h.maps.right))
  ni :=
    h.maps.reg.ni.comp (hy.ni.comp h.maps.regular_back.ni (fun _ _ => trivial)) (fun _ _ => trivial)
  rig x := by
    have le : (c.s j).clip x / R ≤ 1 := by trop [hy.pace.lo]
    have k := div_le_div_of_nonneg_right (h.clip x) hy.pace.pos.le
    let U := ball x ((c.s j).clip x / R)
    have hd {z} (hz : z ∈ U) : dist (P z) (P x) < (c.s j).clip x / R := by
      unfold U at hz
      rw [mem_ball, dist_eq_norm] at hz
      rw [dist_eq_norm]
      exact (h.back.lip.one z x).trans_lt hz
    have r := (hy.rig (P x)).comp
      ((h.back.rig x).mono (ball_subset_ball le)) (fun _ hz => (hd hz).trans_le k)
    exact (h.bend.rig _).comp r
      (fun _ hz => (hy.near.isometry.dist_eq ..).trans_lt ((hd hz).trans_le le))

private theorem remainder (h : Edge c i) {u} (hy : Soft size Y)
    (hi : Soft graphGain (Y - u)) :
    Soft graphGain (surge c i Y - id - (Bend.linear Q u) ∘ P) := by
  have qd := differentiableOn_univ.mp h.maps.reg.diff
  have rem := h.bend.remainder qd (Real.exp_pos _) size_lt hy
  have rem' : Soft graphGain _ := rem.mono (by trop [d_big])
  have tang : Soft graphGain (Bend.linear Q Y - Bend.linear Q u) := by
    simpa only [map_sub, div_one, mul_one] using h.bend.tangent qd (Real.exp_pos _) hi
  have k := rem'.add tang
  rw [sub_add_sub_cancel] at k
  rw [h.disp]
  exact k.comp h.back.lip

private theorem guide (h : Edge c i) {a} (ha : a ≤ c.n) :
    c.g.guide a = atGuide (c.s a).span := by
  rw [Seg.guide, Shape.span, h.good.shape.radius ha, h.good.shape.m ha]

/-- Linearizing the surge in the incoming height produces exactly the
modeled height lift over the disk of interest. -/
private theorem trace_linear (h : Edge c i) (v : Height) (b) {x} (hx : x ⬝ᵥ x ≤ 1) :
    Bend.linear Q (extension (c.s i) v) (P (atGuide (c.s j).span b x)) 2 =
      c.lift i j v b x := by
  rw [← h.guide (Hyper.hsucc_le h.idx), ← h.maps.guide b x hx, h.maps.left,
    Course.lift, ← h.maps.normal b x hx, h.guide h.idx.le]
  change fderiv 𝓡 Q _ (extension (c.s i) v _) 2 = _
  rw [extension_guide (h.good.node h.idx.le), map_smul, Pi.smul_apply, smul_eq_mul,
    jacobianWithin_apply, dirDerivWithin, fderivWithin_univ, mul_comm]

/-- Vertical error on the guides has the small size; for the `m`-scaled
oscillation bound use softness (Lipschitz norm control) of the remainder.
This suffices for a landing against the model. -/
private theorem landing (h : Edge c i) (hy : Sway (c.s i) R (id + Y)) {v}
    (hi : Soft graphGain (Y - extension (c.s i) v))
    (hv : Height.Fits ‖(c.s i).m‖ R hBroad v) :
    Landing (c.s j) R (surge c i Y) (c.lift i j v) := by
  have hs := h.sway hy
  have hl := h.good.lift_unit (Hyper.le_hsucc i) (Hyper.hsucc_le h.idx) (h.good.m_next h.idx).symm
    hy.pace.lo hv
  let e := surge c i Y - id - (Bend.linear Q (extension (c.s i) v)) ∘ P
  have he : Soft graphGain e := h.remainder hy.soft hi
  let u := atGuide (c.s j).span
  have k b x (hx : x ⬝ᵥ x ≤ 1) :
      traceHeight (c.s j) (surge c i Y) b x - c.lift i j v b x = e (u b x) 2 := by
    rw [← h.trace_linear v b hx]
    rfl
  refine ⟨hs.pace, hs.max, hl, hs.graph_rig, ?_, ?_⟩
  · intro b
    rw [k _ _ (by simp)]
    exact (norm_le_pi_norm _ _).trans (he.bound _)
  · intro b x hx
    rw [k b x hx, k b 0 (by simp)]
    have d : ‖u b x - u b 0‖ ≤ ‖(c.s j).m‖ := by
      simpa [u, atGuide, ← mk3_sub, norm_smul, hs.good.norm_span] using
        mul_le_of_le_one_right (norm_nonneg (c.s j).m) (norm_of_dot hx)
    rw [mul_comm]
    exact (norm_le_pi_norm (e (u b x) - e (u b 0)) 2).trans
      ((he.lip _ _).trans (mul_le_mul_of_nonneg_left d he.nonneg))

private theorem pass_eq (h : Edge c i) (d : Data) :
    c.pass i j d = d.reset P := by
  have k : (c.pass i j d).reset Q = d := by
    rw [Data.reset_eq _ h.maps.det]
    funext x
    exact congrArg d (h.maps.left x)
  have e := Data.reset_comp (c.pass i j d) h.maps.reg h.maps.regular_back
  have e' : Q ∘ P = id := funext h.maps.right
  rwa [k, e', Data.reset_id] at e

/-- Factoring the final chart through the nominal map. -/
private theorem pass_end (h : Edge c i) (hs : Sway (c.s j) R (surge c i Y)) (d : Data) :
    d.reset (invFun (chart Q Y)) =
      (c.pass i j d).reset (invFun (surge c i Y)) := by
  let F := surge c i Y
  have k : chart Q Y = F ∘ Q := by
    funext x
    change _ = (Q ∘ (id + Y)) (P (Q x))
    rw [h.maps.left]
    rfl
  have e : invFun (chart Q Y) = P ∘ invFun F := by
    rw [k]
    have l : LeftInverse (P ∘ invFun F) (F ∘ Q) := hs.near.left.comp h.maps.left
    have r : LeftInverse (F ∘ Q) (P ∘ invFun F) := hs.near.right.comp h.maps.right
    exact (leftInverse_invFun l.injective).eq_rightInverse r
  rw [e, h.pass_eq]
  exact Data.reset_comp d h.maps.regular_back hs.regular_inv

private theorem surge_plot (h : Edge c i) {Y : 𝓡 → AsymptoticVector3 → AsymptoticVector3}
    (hy : ∀ z, ‖z‖ < 1 → Soft size (Y z)) (dy : ∀ x, Disc fun z => Y z x) (x) :
    Disc (fun z => surge c i (Y z) x) := by
  apply h.bend.rig (P x) ((Disc.const (P x)).add (dy (P x)))
  intro z hz
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
  exact ((hy z hz).bound _).trans_lt size_lt

end Edge

variable {c : Course} {i : Hyper ℕ} {σ : 𝓡} {x : Knot} {R : ℝ}

private theorem depart (hc : c.Good) (hi : i < c.n) (hσ : InRange σ) (hr : HRate R)
    (hx : Knot.Fine (c.s i) R x) :
    Departure 1 R (c.s i) (c.f i) c.dur σ x where
  good := hc.node hi.le
  rate := hr
  pose := le_rfl
  ceiling := by trop [rate_big]
  trek := hc.plays.suits hi
  dur := hc.dur
  stress := hσ
  fits := hx.broad

variable [FarApart] [Ample] [Solver] [SolverOK]

attribute [local instance] assembly

private theorem arrive (hc : c.Good) (hi : i < c.n)
    (h : Departure 1 R (c.s i) (c.f i) c.dur σ x) :
    Arrival (c.s (i + 1)) R (c.pass i (i + 1) (endData (regular c i σ x)))
      (surge c i (endY (regular c i σ x))) (c.lift i (i + 1) x.2) :=
  ⟨hc.secure (Hyper.le_hsucc _) (Hyper.hsucc_le hi) h.secure,
    Edge.landing ⟨hc, hi⟩ (h.floats_fine (by simpa using h.rate.pace.lo))
      h.advance h.fits.height⟩

theorem strides (hc : c.Good) (hi : i < c.n) (hσ : InRange σ)
    (hr : HRate R) (hx : Knot.Fine (c.s i) R x) :
    Stride R c i σ x (stride c i σ x) := by
  have h := depart hc hi hσ hr hx
  have k := arrive hc hi h
  have err := k.error (d₀ := c.pass i (i + 1) x.1)
    (hc.pass (Hyper.le_hsucc _) (Hyper.hsucc_le hi) h.inc)
  refine ⟨h.hop ?_, err⟩
  have e := Edge.pass_end ⟨hc, hi⟩ k.land.sway (endData (regular c i σ x))
  conv at e => lhs; rw [← hc.plays.endpoint hi]
  exact e.trans k.match_data.symm

theorem plot_stride {σ : 𝓡 → 𝓡} {x : 𝓡 → Knot}
    (hc : c.Good) (hi : i < c.n) (hr : HRate R)
    (hx : ∀ z, ‖z‖ < 1 → InRange (σ z) ∧ Knot.Fine (c.s i) R (x z))
    (dσ : Disc σ) (dx : Knot.Plot x) :
    Crossing.Plot (fun z => stride c i (σ z) (x z)) := by
  have h z hz := depart hc hi (hx z hz).1 hr (hx z hz).2
  have dr : Route.Plot (fun z => regular c i (σ z) (x z)) :=
    plot_launch (.const _) dσ dx
  obtain ⟨dd, dy⟩ := SolverOK.plot (fun z hz => (h z hz).valid) dr
  have df := Edge.surge_plot ⟨hc, hi⟩ (fun z hz => (h z hz).floats.soft) dy
  have dp := plot_board (fun z hz => arrive hc hi (h z hz))
    (Course.pass_plot dd) df (Course.lift_plot dx.height)
  exact ⟨dr, dp⟩

theorem bulk_stride {x : Hyper ℕ → Knot}
    (hc : c.Good) (hσ : InRange σ) (hr : HRate R)
    (hx : ∀ i, i < c.n → Knot.Fine (c.s i) R (x i))
    (nx : Knot.Bulk c.steps x) :
    Route.Bulk c.steps (fun i => (stride c i σ (x i)).route) ∧
    Knot.Bulk c.steps (fun i => (stride c i σ (x i)).stop) := by
  have h i hi := depart hc hi hσ hr (hx i hi)
  let a i := regular c i σ (x i)
  have ni : NearlyInternalOn id c.steps := NearlyInternalOn.id
  have nj : NearlyInternalOn (fun i => i + 1) c.steps := by ni_hyper
  have ns := hc.batch ni (fun _ hi => show _ ≤ c.n from le_of_lt hi)
  have nl : Height.Bulk c.steps (fun i => (x i).2) := nx.height
  have ne := many_extension ns nl
  have na : Route.Bulk c.steps a :=
    ⟨ns.radius, ns.m, hc.plays.ni, .const _, .const _, nx.data, ne⟩
  obtain ⟨nd, ny⟩ := SolverOK.ni (c := a) (fun i hi => (h i hi).valid) na
  have nf : Many c.steps (fun i => surge c i (endY (a i))) := by
    have np : Many c.steps (fun i => id + endY (a i)) := Many.arg.add ny
    exact (hc.many_f ni nj).chain (np.chain (hc.many_back ni nj))
  have k := bulk_board (fun i hi => arrive hc hi (h i hi))
    (hc.batch nj (fun _ hi => Hyper.hsucc_le hi)) (hc.many_pass ni nj nd) nf
    (hc.bulk_lift ni nj nl)
  exact ⟨na, k⟩

end Stitch

/-!
## Trimming

When the tier being played is too high for the current rate, it's an
idle step. Though the final displacement need not be budgeted at the
current rate, graph extraction still has the current rate: use the
idle low-exit lemma for an alternate map.

The term subtracted from the outgoing graph here is the incoming
height plus the predicted effect. It is important to handle both
planes at once and to preserve exact parity even for small pulse
amplitude.
-/

namespace Stitch
open Step

attribute [local instance] assembly

variable [Scale] [Params]

/-- Use an alternate map to see rigidity of extracted graph. -/
private theorem low [Ample] [FarApart] {s R y Y}
    (hx : Sway s R (id + y)) (hy : Near size (id + Y))
    (hr : HRate R) (h : PrescribedStep.LowExit y Y) (b x) :
    RigOn (extract s (id + Y) b) (ball x R⁻¹) := by
  obtain ⟨G, rg, jet, matchLevels⟩ := h
  have hp : 0 < R⁻¹ := inv_pos.mpr hx.pace.pos
  have hr' : R⁻¹ ≤ ‖farScale‖ := by trop [Ample.budget, hr.1, hx.pace.lo]
  have rd (x) : RigOn G (ball x R⁻¹) :=
    (rigOn_ball_of_cjet (hp.trans_le hr') (rg.mono (subset_univ _))
      (fun _ _ => jet _)).mono (ball_subset_ball hr')
  have k : Near size (id + G) := by
    have hb x : ‖G x‖ ≤ de (-1.77) := (jet x).norm
    exact (soft_of_rig hp (by trop [hx.pace.lo]) hb rd
      (by trop [d_big, hr.2])).near size_lt
  have n := k.comp hx.near
  rw [extract_eq hy n matchLevels]
  apply rig_extract hx.good hx.pace.pos n
  intro u
  have le : ‖s.m‖ / R ≤ R⁻¹ := by trop [hx.good.m_le, hx.pace.pos]
  exact (RigOn.id.add (rd _)).comp (hx.fine u)
    (fun _ hz => (hx.near.isometry.dist_eq ..).trans_lt ((mem_ball.mp hz).trans_le le))

/-- Endpoint pose is rigid everywhere at the pose rate, since
it's supported on the unit ball. -/
private theorem pose_rig {r f} (hr : 1 ≤ r) (h : PrescribedStep.Suits r f) (x) :
    RigOn (f.p 1) (ball x r⁻¹) := by
  have dist {y} (hy : y ∈ ball x r⁻¹) : ‖y - x‖ < 1 := by
    rw [mem_ball, dist_eq_norm] at hy
    trop [hy, hr]
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · exact rigOn_ball_of_cjet (by trop [hr]) ((h.pose _).reg.mono (subset_univ _))
      (fun y hy => (h.pose _).here y (by trop [hx, dist hy]))
  · exact RigOn.id.congr (fun y hy => (h.support y (by trop [hx, dist hy])).symm)

/-- Valid context for a single trim pulse in a trial. -/
private structure Shot (j : ℕ) (t : Slot) (p : Pulse) (σ : 𝓡) (x : Knot) : Prop where
  slot : t.Good
  range : InRange σ
  index : j ≤ numTiers
  pulse : Pulse.Suits j t.i p
  fits : Knot.Broad t.s (freq j) x

variable {j : ℕ} {t : Slot} {p : Pulse} {σ : 𝓡} {x : Knot}

namespace Shot

local notation "M" => PrescribedStep.p (t.trek p) 1
local notation "r" => PrescribedStep.trimRate (freq t.i)
local notation "R" => freq j

private theorem active (h : Shot j t p σ x) :
    PrescribedStep.Active (freq t.i) p.a p.w :=
  ⟨h.pulse.amp, fun b => (h.pulse.fits b).actuator (Real.exp_pos _)⟩

private theorem spec (h : Shot j t p σ x) :
    PrescribedStep.TrimSpec t.s.radius (freq t.i) (t.program 0 0) p.a p.w (t.trek p) :=
  h.slot.program.play h.active

private theorem departure (h : Shot j t p σ x) :
    Departure r R t.s (t.trek p) t.dur σ x where
  good := h.slot.shape
  rate := HRate.freq' h.index
  pose := one_le_pow₀ (one_lt_freq _).le
  ceiling := trimRate_le t.i
  trek := h.spec.toSuits
  dur := h.slot.dur
  stress := h.range
  fits := h.fits

private theorem rig (h : Shot j t p σ x) (u) :
    RigOn M (ball u r⁻¹) :=
  pose_rig h.departure.pose h.departure.trek u

private theorem profile (h : Shot j t p σ x) :
    Height.Fits ‖t.s.m‖ R hBroad (x.2 + p.effect) := by
  apply h.fits.height.add
  rw [h.slot.m, norm_one, Pulse.effect]
  rcases lt_or_ge t.i.val j with hlt | hge
  · have k := h.pulse.fits.rate (Real.exp_pos _) (freq_mono hlt.le)
    exact (k.smul _).mono zero_le_one (by trop [h.pulse.amp, d_big])
  · rw [h.pulse.idle hge, sq, mul_zero, zero_smul]
    exact .zero zero_le_one (Real.exp_pos _).le

variable [FarApart]

private theorem near (h : Shot j t p σ x) : Near size M := by
  refine ⟨size_lt, ?_⟩
  have hM u : ‖M u - u‖ ≤ de (-1.70) := (h.spec.endpoint u).trans
    (by trop [h.pulse.amp, d_big])
  have ha := h.departure.pose
  exact soft_of_rig (by trop [ha] : 0 < r⁻¹) (by trop [ha])
    (f := M - id) hM (fun u => (h.rig u).sub .id)
    (by trop [d_big, ha, h.departure.ceiling])

private theorem drift_sway (h : Shot j t p σ x)
    {S Y} (hl : r ≤ S) (hy : Sway t.s S (id + Y)) :
    Sway t.s S (drift t p Y) where
  good := hy.good
  pace := hy.pace
  near := h.near.comp hy.near
  equiv := Equivariant.comp (F := M) h.spec.equiv hy.equiv
  ni := (h.spec.pose _).reg.ni.comp hy.ni (fun _ _ => trivial)
  rig u := by
    have le : t.s.clip u / S ≤ r⁻¹ := by trop [hl, h.departure.pose]
    exact (h.rig _).comp (hy.rig u) (fun _ hz =>
      (hy.near.isometry.dist_eq ..).trans_lt ((mem_ball.mp hz).trans_le le))

variable [Ample] [Solver] [SolverOK]

local notation "query" => trimming t p σ x
local notation "Y" => endY query

private theorem sway (h : Shot j t p σ x) :
    Sway t.s maxRate (drift t p Y) :=
  h.drift_sway (h.departure.ceiling.trans pose_le_rate) h.departure.floats

/-- Here `m = 1`, so a plain displacement approximation suffices.
Bound slip in actuator, direct actuator error, and drift beyond the initial frame. -/
private theorem trace_error (h : Shot j t p σ x) (b) {u} (hu : u ⬝ᵥ u ≤ 1) :
    ‖traceHeight t.s (drift t p Y) b u - (x.2 b u + p.effect b u)‖ ≤ graphGain := by
  let y := atGuide t.s.span b u
  let z := y + Y y
  have near : ‖z - y‖ ≤ size := by
    rw [show z - y = Y y by simp [z]]
    exact h.departure.floats.soft.bound y
  have shift : ‖(M z 2 - z 2) - (M y 2 - y 2)‖ ≤ graphGain :=
    (norm_le_pi_norm ((M z - z) - (M y - y)) 2).trans
      ((h.near.disp.lip z y).trans (by trop [near, d_big]))
  have effect : ‖M y 2 - y 2 - p.effect b u‖ ≤ graphGain := by
    unfold y
    rw [Shape.span, h.slot.m, mul_one]
    exact (h.spec.vertical _ _ hu).trans (by trop [h.pulse.amp, d_big])
  have ve : extension t.s x.2 y 2 = x.2 b u := by
    simp [y, extension_guide h.slot.shape, asymptoticUnitVec]
  have tail : ‖z 2 - y 2 - x.2 b u‖ ≤ graphGain := by
    rw [← ve]
    unfold z
    rw [Pi.add_apply, add_sub_cancel_left]
    exact (norm_le_pi_norm (Y y - extension t.s x.2 y) 2).trans (h.departure.advance.bound y)
  change ‖M z 2 - y 2 - _‖ ≤ _
  rw [show M z 2 - y 2 - (x.2 b u + p.effect b u) =
    (M z 2 - z 2 - (M y 2 - y 2)) +
    (M y 2 - y 2 - p.effect b u) +
    (z 2 - y 2 - x.2 b u) by abel]
  exact um_add (um_add shift effect) tail

private theorem graph_rig (h : Shot j t p σ x) (b u) :
    RigOn (extract t.s (drift t p Y) b) (ball u R⁻¹) := by
  rcases lt_or_ge t.i.val j with hlt | hge
  · have hl := (freq_succeeds t.i).trans (freq_mono (Nat.succ_le_of_lt hlt))
    have hl' : r ≤ R := by trop [hl, h.departure.pose]
    exact (h.drift_sway hl' (h.departure.floats_fine hl)).graph_rig b u
  · have hz := h.pulse.idle hge
    have hi : PrescribedStep.Idle r (t.trek p) :=
      (h.spec.path_eq hz).symm ▸ h.slot.program.idle
    have m : M = id := by
      funext y
      have k := h.spec.endpoint y
      rwa [hz, norm_zero, sq, zero_mul, zero_mul, norm_le_zero_iff, sub_eq_zero] at k
    have hd : drift t p Y = id + Y := by rw [drift, chart, m, id_comp]
    rw [hd]
    exact low h.departure.home_sway h.departure.floats.near h.departure.rate
      (SolverOK.idle h.departure.valid h.slot.m hi) b u

private theorem arrival (h : Shot j t p σ x) :
    Arrival t.s R (endData query) (drift t p Y) (x.2 + p.effect) := by
  have cen (b) : ‖traceHeight t.s (drift t p Y) b 0 - (x.2 + p.effect : Height) b 0‖ ≤ graphGain :=
    h.trace_error b (by simp)
  refine ⟨h.departure.secure,
    h.departure.rate.pace, h.sway, h.profile, h.graph_rig, cen, ?_⟩
  intro b u hu
  rw [h.slot.m, norm_one, one_mul]
  exact um_sub (h.trace_error b hu) (cen b)

omit [Params] [Ample] [SolverOK] [FarApart] in
private theorem congr_stop {q : Pulse}
    (hm : M = (t.trek q).p 1) (he : p.effect = q.effect)
    (hd : endData query = endData (trimming t q σ x))
    (hy : Y = endY (trimming t q σ x)) :
    (stroke t p σ x).stop = (stroke t q σ x).stop := by
  change board t.s _ (drift t p _) (x.2 + p.effect) =
    board t.s _ (drift t q _) (x.2 + q.effect)
  rw [drift, drift, he, hd, hy, hm]

end Shot

variable [FarApart] [Ample] [Solver] [SolverOK]

theorem alike {q : Pulse} (ht : t.Good) (hσ : InRange σ) (hj : j ≤ numTiers)
    (hp : Pulse.Suits j t.i p) (hq : Pulse.Suits j t.i q)
    (hx : Knot.Broad t.s (freq j) x) (he : p.Alike q) :
    (stroke t p σ x).stop = (stroke t q σ x).stop := by
  have h : Shot j t p σ x := ⟨ht, hσ, hj, hp, hx⟩
  have k : Shot j t q σ x := ⟨ht, hσ, hj, hq, hx⟩
  rcases he with rfl | ⟨zp, zq⟩ | rfl
  · rfl
  · have e := (h.spec.path_eq zp).trans (k.spec.path_eq zq).symm
    have eq : trimming t p σ x = trimming t q σ x := by rw [trimming, trimming, e]
    exact Shot.congr_stop (by rw [e]) (by simp [Pulse.effect, zp, zq])
      (congrArg _ eq) (congrArg _ eq)
  · have g := SolverOK.same h.departure.valid k.departure.valid rfl
      (ht.program.parity k.active)
    exact Shot.congr_stop (ht.program.even k.active) (by simp [Pulse.effect]) g.1 g.2

theorem strokes (ht : t.Good) (hσ : InRange σ) (hj : j ≤ numTiers)
    (hp : Pulse.Suits j t.i p) (hx : Knot.Broad t.s (freq j) x) :
    Stroke (freq j) t p σ x (stroke t p σ x) := by
  have h : Shot j t p σ x := ⟨ht, hσ, hj, hp, hx⟩
  have k := h.arrival
  refine ⟨h.departure.hop k.match_data.symm, k.broad, ?_⟩
  rw [sub_sub]
  have e := k.land.error
  rw [ht.m, norm_one] at e
  exact e.mono zero_le_one (by trop [d_big])

variable {p : 𝓡 → Pulse} {σ : 𝓡 → 𝓡} {x : 𝓡 → Knot}

private theorem plot_drift (h : ∀ z, ‖z‖ < 1 → Shot j t (p z) (σ z) (x z))
    (dt : PrescribedStep.Variation (fun z => t.trek (p z)))
    (dy : ∀ y, Disc fun z => endY (trimming t (p z) (σ z) (x z)) y) (y) :
    Disc (fun z => drift t (p z) (endY (trimming t (p z) (σ z) (x z))) y) := by
  refine disc_diag_of_rigOn (f := fun z => (t.trek (p z)).p 1) (A := max ‖y‖ 1)
    (fun z hz => (h z hz).rig y) (fun u _ => dt.disc 1 u) ?_
    ((Disc.const y).add (dy y)) ?_
  · intro z hz u hu
    rw [mem_ball, dist_eq_norm] at hu
    have hu' : ‖(t.trek (p z)).p 1 u - u‖ ≤ size := (h z hz).near.disp.bound u
    trop [hu', hu, (h z hz).departure.pose, d_big]
  · intro z hz
    rw [mem_ball, dist_eq_norm, Pi.add_apply, id_eq, add_sub_cancel_left]
    have k := (h z hz).departure
    exact (k.floats.soft.bound y).trans_lt
      (by trop [k.ceiling, k.pose, d_big])

theorem plot_stroke (ht : t.Good) (hj : j ≤ numTiers)
    (he : ∀ z, ‖z‖ < 1 → InRange (σ z) ∧ Pulse.Suits j t.i (p z) ∧
      Knot.Broad t.s (freq j) (x z))
    (dp : Pulse.Plot p) (dσ : Disc σ) (dx : Knot.Plot x) :
    Crossing.Plot (fun z => stroke t (p z) (σ z) (x z)) := by
  have h z (hz : ‖z‖ < 1) : Shot j t (p z) (σ z) (x z) :=
    ⟨ht, (he z hz).1, hj, (he z hz).2.1, (he z hz).2.2⟩
  have dt : PrescribedStep.Variation (fun z => t.trek (p z)) :=
    ht.program.variation (fun z hz => (h z hz).active) dp.a dp.w
  have dr : Route.Plot (fun z => trimming t (p z) (σ z) (x z)) :=
    plot_launch dt dσ dx
  obtain ⟨dd, dy⟩ := SolverOK.plot (fun z hz => (h z hz).departure.valid) dr
  have dl : Height.Plot (fun z => (x z).2 + (p z).effect) :=
    fun b u => (dx.height b u).add ((dp.a.pow 2).smul (dp.w b u))
  have db := plot_board (fun z hz => (h z hz).arrival) dd (plot_drift h dt dy) dl
  exact ⟨dr, db⟩

end Stitch

open Step

attribute [local instance] Stitch.assembly

private theorem assembled [Scale] [Params] [FarApart] [Ample] [Solver] [SolverOK] : BridgeOK where
  plain := Stitch.vacant
  land := Stitch.terminal
  plot_land := Stitch.plot_terminal
  strides := Stitch.strides
  bulk_stride := Stitch.bulk_stride
  plot_stride := Stitch.plot_stride
  strokes := Stitch.strokes
  alike := Stitch.alike
  plot_stroke := Stitch.plot_stroke

public theorem buildBridge :
    WStep (FarApart Ample SolverOK) (KnotCrossingOperators : BridgeOK) := by
  filter_upwards with p
  intros
  exact ⟨Stitch.assembly, assembled⟩

end HarmonicTransfer.Tip

end

end OAI.MathematicalPhysics.NavierStokes
