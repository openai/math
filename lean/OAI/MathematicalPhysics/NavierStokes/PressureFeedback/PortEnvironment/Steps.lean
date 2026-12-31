module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Spring
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.LateReanchoring
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
import OAI.Analysis.AsymptoticField.CauchyInvariants
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Prices
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Mask.Prompting

/-!
# Contraction weight and final world installation

Last common quantitative ingredient (corridors) for P and K; assembly of
the three RI worlds; certification `provide` of installer services.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open OAI.Analysis.Harmonic.SolidHarmonic OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PortEnvironment

/-!
## Contracting depth weight

Even if sharp frame control is only known after anchoring,
and even if restricted to the through-vorticity corridors.
On a corridor the old and new anchored frames are bar-priced.
When multiplied relatively, the anchor cancels, leaving a ratio
of scales `(d_old/d_new)^2` in addition to the pricing factors.
The weight `(d^2)⁻¹` at our gauge depth (in K: undipped) cancels this ratio, while
vorticity pays for the pricing factors (and a strict factor 4).

Outside corridors, vorticity vanishes. We only need control at the
*target* frame if the source is spinning; use conservation.
-/

section

open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

namespace Corridor

variable [Scale]
open Geo Matrix

lemma offset {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) :
    ‖(scale a)⁻¹ * scale b‖ ≤ (a / b) ^ 2 := by
  have ha := hb.trans_le hab
  rw [scale_inverse, scale, diagonal_mul_diagonal, norm_diagonal,
    pi_norm_le_iff_of_nonneg (sq_nonneg _)]
  intro i
  fin_cases i <;> simp [norm_rod hb, norm_rod ha] <;> trop [hb, hab]

lemma transfer (Fs Ft M : AsymptoticMatrix3) {a b : ℝ} (hb : 0 < b) (hab : b ≤ a)
    (hm : IsUnit M.det) :
    ‖Ft⁻¹ᵀ * Fsᵀ‖ ≤
      ‖bar a (Fs * M)‖ * ((a / b) ^ 2 * ‖(bar b (Ft * M))⁻¹‖) := by
  let A := bar a (Fs * M)
  let B := bar b (Ft * M)
  let R := (scale a)⁻¹ * scale b
  have e : A * (R * B⁻¹) = Fs * Ft⁻¹ := by
    unfold A R B
    rw [mul_assoc, scale_inv_bar, ← mul_assoc, bar_unscale, Matrix.mul_inv_rev,
      mul_assoc, ← mul_assoc M, mul_nonsing_inv _ hm, one_mul]
  rw [← transpose_mul, norm_transpose, ← e]
  trop [norm_matMul_le A (R * B⁻¹), norm_matMul_le R B⁻¹, offset hb hab]

end Corridor

open Cadence Ports PressureFeedback
open HarmonicTransfer (FarApart)
open BufferedCylinder (Day Hall Signal Appointment Dates PaidOK)
namespace Launch

variable [Scale] [p : Params] [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act]
variable [Material.Farm] [LaunchLabels.Address] [BufferedCylinder.Appointment]

def spinning (Y : StressInverse.Vec) (q : StressInverse.ST) :=
    MovingDomain.curlY Y (MovingDomain.dot Y) q ≠ 0

structure Corridors (L : Launch) (Y : StressInverse.Vec) (d : 𝓡 → ℝ)
    (P : ℝ) (M : AsymptoticVector3 → AsymptoticMatrix3) : Prop where
  cost : 1 ≤ P
  floor {t} : t ≤ L.activate + 3 * StressInverse.tick → 4 * P ^ 3 ≤ d t
  vortex : ∀ q ∈ L.domain, ‖Geo.skew Y q‖ ≤ P / d q.1
  run : ∀ q ∈ L.domain, spinning Y q →
    let A := Geo.bar (d q.1) (MovingDomain.frame Y q * M q.2)
    IsUnit (M q.2).det ∧ ‖A‖ ≤ P ∧ ‖A⁻¹‖ ≤ P

namespace Corridors

variable {L : Launch} {d : 𝓡 → ℝ} {Y h : StressInverse.Vec}
variable {P : ℝ} {M : AsymptoticVector3 → AsymptoticMatrix3}
variable {s t : 𝓡} {x : AsymptoticVector3}

omit [BufferedCylinder.Appointment] in
lemma retains (law : MovingDomain.Euler L.domain L.work Y h 0)
    (path : ∀ r ∈ uIcc s t, (r, x) ∈ L.domain) (hs : spinning Y (s, x)) :
    spinning Y (t, x) := by
  have n (q) (hq : q ∈ L.domain) :=
    (law.move.swirl_zero_iff (law.reg.regAt (law.move.nhds hq)) hq).not
  apply (n _ (path _ right_mem_uIcc)).mp
  rw [law.cauchy_free path (fun _ _ => MovingDomain.curlY_const 0)]
  exact (n _ (path _ left_mem_uIcc)).mpr hs

lemma contract (c : L.Corridors Y d P M) (g : L.Gauge d)
    (law : MovingDomain.Euler L.domain L.work Y h 0)
    (path : ∀ r ∈ uIcc s t, (r, x) ∈ L.domain)
    (lt : d t ≤ d s) (early : s ≤ L.activate + 3 * StressInverse.tick) :
    ‖(MovingDomain.frame Y (t, x))⁻¹ᵀ * (MovingDomain.frame Y (s, x))ᵀ‖ *
      ‖Geo.skew Y (s, x)‖ * (d s ^ 2)⁻¹ ≤
      (d t ^ 2)⁻¹ / 4 := by
  by_cases spin : spinning Y (s, x)
  · have hs := path _ left_mem_uIcc
    obtain ⟨unit, a₁, _⟩ := c.run _ hs spin
    have at' := (c.run _ (path _ right_mem_uIcc) (retains law path spin)).2.2
    have key := Corridor.transfer (MovingDomain.frame Y (s, x)) (MovingDomain.frame Y (t, x)) _
      (zero_lt_one.trans_le (g.lo t)) lt unit
    trop [g.lo s, g.lo t, c.cost, c.floor early, c.vortex _ hs, a₁, at', key, StressInverse.four]
  · rw [norm_skew, not_ne_iff.mp spin, norm_zero, mul_zero, zero_mul]
    positivity

variable [FarApart] [GridOK] [BufferedCylinder.Dates]

omit [BufferedCylinder.Appointment] in
lemma path (ht : t ∈ L.clock.dom) (hs : s ∈ uIcc L.onset t)
    (hx : x ∈ MovingDomain.fibre L.domain s) :
    ∀ r ∈ uIcc s t, (r, x) ∈ L.domain := by
  intro r hr
  have h := L.connected.uIcc_subset (L.dom.mp hx).1 ht hr
  refine (L.increase h ?_).1 hx
  rcases uIcc_subset_uIcc_union_uIcc (b := r) hs with h | h
  · exact h
  rw [eq_of_mem_uIcc_of_mem_uIcc h hr]
  exact right_mem_uIcc

variable [Calendar] [BufferedCylinder.Signal]

lemma weight (y : Cargo) (c : L.Corridors y.Y d P M) (g : L.Gauge d)
    (law : MovingDomain.Euler L.domain L.work y.Y h 0) :
    (L.desk y).Weight (fun t => (d t ^ 2)⁻¹) where
  lo t _ := by
    change L.tier.resolution⁻¹ ≤ _
    ratify L.tier [g.lo t, g.hi t]
  hi t _ := by
    change _ ≤ L.tier.G
    ratify L.tier [g.lo t]
  same _ ht _ hs := by rw [g.same ht hs]
  receipt t _ h := by
    change L.tier.G⁻¹ ≤ _
    rw [pier] at h
    ratify L.tier [g.lo t, g.shallow h]
  contract _ ht _ hs early _ hx :=
    c.contract g law (path ht hs (L.lot_sub hx)) (g.reach ht hs) early

end Corridors
end Launch

namespace Bearing

variable [Scale] [p : Params] [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act]
variable [Material.Farm] [LaunchLabels.Address] [BufferedCylinder.Appointment]
variable [ReferenceMotion.Plate] [Repinning.Base]

variable [FarApart] [GridOK] [Depth₁]
variable {Y : StressInverse.Vec} {x : Repinning.Pack}

lemma P.corridors (hy : P Y x) :
    Launch.Strip.Corridors Y (d₁ nodeStar) (priceP ^ 2) (fun _ => 1) where
  cost := by tfast
  floor h := le_trans (by trop [StressInverse.four]) (Launch.floor_P h)
  vortex q hq := by
    obtain ⟨ht, hx, _⟩ := Launch.Strip.dom.mp hq
    exact ((hy.hero _ ht).curl _ hx).trans <|
      div_le_div_of_nonneg_right (by tfast)
        (zero_le_one.trans (Launch.gauge_P.lo q.1))
  run q hq _ := by
    obtain ⟨ht, hx, _⟩ := Launch.Strip.dom.mp hq
    have hb : ‖Geo.bar (d₁ nodeStar q.1) (MovingDomain.frame Y q)‖ ≤ priceP :=
      ((hy.hero _ ht).frame _ hx).norm
    simp only [mul_one]
    exact ⟨by simp, hb.trans (by tfast),
      Geo.inv_sq_le (by rw [Geo.det_bar, hy.law.move.vol q hq]) hb⟩

variable [WindingPlacement.Interlude] [Depth₂]

lemma K.corridors {ψ} (hy : K Y ψ x) :
    Launch.K.Corridors Y depth old (fun x => (jacobianWithin univ ψ x)⁻¹) where
  cost := by tfast
  floor h := le_trans (by trop [StressInverse.four]) (Launch.floor_K h)
  vortex q hq := by rw [norm_skew]; exact hy.vortex q hq
  run q hq hs := by
    refine ⟨?_, hy.corridor q hq hs⟩
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact (hy.box.unit (Launch.K.dom.mp hq).2.1).inv

end Bearing

end

/-!
## World installation
-/

section

open Cadence Analysis.AsymptoticField Ports MovingDomain PressureFeedback Set
open HarmonicTransfer (FarApart)
open BufferedCylinder (Day Hall Signal Appointment Dates PaidOK)
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] [p : Params] [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act]

open ReferenceMotion
variable [Material.Farm] [LaunchLabels.Address] [BufferedCylinder.Appointment]
variable [ReferenceMotion.Plate] [Repinning.Base]

section
open Bearing

lemma Bearing.K.uptick [WindingPlacement.Interlude] [YardLaws] [GridOK] [FarApart]
    {Y ψ x} (h : Bearing.K Y ψ x) :
    Launch.Berth.Uptick Launch.K Y := by
  intro q hq late v hv
  have hx := (Launch.K.dom.mp hq).2.1
  have hp : ‖paid v‖ ≤ 1 :=
    (StressInverse.cap_mono Launch.K.tier.H_pos Launch.K.tier.H_payZ (Launch.K.payZ_le _) v).trans hv
  have eq : MovingDomain.frame Y q = anchored Y ψ q * jac ψ q.2 := by
    unfold anchored
    rw [mul_assoc, Matrix.nonsing_inv_mul _ (h.box.unit hx), mul_one]
  rw [eq, ← Matrix.mulVec_mulVec]
  exact (norm_mulVec_le ..).trans
    (by trop [h.after q hq late, h.box.paid_shift hx hp])

end

namespace Launch

variable [BufferedCylinder.Signal] [Return.Baseline]
variable [FarApart] [GridOK] [BufferedCylinder.Dates] [Calendar] [Routes] [BufferedCylinder.PaidOK]

variable [BufferedCylinder.AppointmentOK] [BufferedCylinder.SignalOK] [YardLaws]
variable [Repinning.Profile] [Depth₁] [JoinedLayer.Page] [Days] [Plate.Static] [Plate.Room]
variable [Plate.Clear] [Plate.Reserve] [Safety]

private lemma world {L : Launch} {c : Cargo} {x}
    (hy : L.Berth c.Y x) (hu : Berth.Uptick L c.Y) (fee : Repinning.Cheap L.dial x)
    (box : Bearing.Box c.psi) (star : L.SkyMap c)
    (rib : (L.desk c).Ribbon)
    (depth : L.tier = .E → (L.desk c).DepthE)
    (weight : L.tier ≠ .E → ∃ w, (L.desk c).Weight w)
    (simple : L.tier ≠ .K → c.psi = id)
    (anchor : L.tier = .K → (L.desk c).AnchorK)
    (circle : L.tier = .E → ∃ I Δ m g, (L.desk c).Circle I Δ m g)
    (other : L.tier ≠ .E → c.circleV = 0 ∧ c.circleS = 0) :
    (L.desk c).World where
  timing := L.timing c
  layout := star.layout
  ribbon := rib
  depth := depth
  weight := weight
  columns :=
    { simple := simple
      tangent := fun _ hq _ i hi j hj => hy.tangent hq i j hi hj
      anchor := anchor
      body := box.body L }
  look := hy.look c hu
  station := L.station fee c hy
  room _ := Berth.room c hy
  circle := circle
  no_circle := other

section
variable [Geo.RibbonTheory]

lemma world_P {Y x} (hy : Bearing.P Y x) (fee : Repinning.Cheap Ghost.dial x) :
    (Strip.desk (cargoP Y)).World :=
  have sub : Strip.dial.Sub Ghost.dial := stepP.trans step₂
  have h := plain_P hy
  world hy.toBerth h.uptick (fee.restrict Ghost.dial_ok sub)
    Bearing.Box.id_box (by rw [SkyMap, ite_eq_right h.stage]; rfl) h.ribbon
    (depth := by intro e; cases e)
    (weight := fun _ => ⟨_, hy.corridors.weight _ gauge_P hy.law⟩)
    (simple := fun _ => rfl)
    (anchor := by intro e; cases e)
    (circle := by intro e; cases e)
    (other := fun _ => ⟨rfl, rfl⟩)

variable [Plate.OnScreen] [Plate.CurrentLaws] [Plate.Charges] [Plate.Sharp] [LaunchLabels.AddressOK]

lemma world_E {L : Launch} (e : L.E) :
    (L.desk cargoE).World :=
  world e.berth e.plain.uptick (Repinning.Profile.resident L.dial_ok).cheap
    Bearing.Box.id_box (by rw [SkyMap, ite_eq_right e.stage]; rfl) e.plain.ribbon
    (depth := fun _ => e.depthE)
    (weight := fun ne => (ne e).elim)
    (simple := fun _ => rfl)
    (anchor := fun k => by cases e.tier_eq.symm.trans k)
    (circle := fun _ => ⟨_, _, _, _, e.circle⟩)
    (other := fun ne => (ne e).elim)

end

variable [WindingPlacement.Interlude] [Depth₂] [EpochAPI] [Geo.CollarTheory]

lemma world_K {Y ψ x sun moon} (hy : Bearing.K Y ψ x) (fee : Repinning.Cheap Strip.dial x)
    (hs : Era.Sun sun) (hwa : Awake (Era.sun sun) Y) (hm : ∀ c ∈ moon, Era.Moon c) :
    (K.desk (cargoK Y ψ sun moon)).World :=
  world hy.toBerth hy.uptick (fee.restrict Strip.dial_ok stepK) hy.box
    (by rw [SkyMap, ite_eq_left rfl]; exact ⟨_, _, hs, hm, rfl⟩)
    (ribbon_K hy hs hwa hm)
    (depth := by intro e; cases e)
    (weight := fun _ => ⟨_, hy.corridors.weight _ gauge_K hy.law⟩)
    (simple := fun ne => (ne rfl).elim)
    (anchor := fun _ => hy.anchor sun moon)
    (circle := by intro e; cases e)
    (other := fun _ => ⟨rfl, rfl⟩)

end Launch

end

/-!
## Installer wiring
-/

section

open Cadence Analysis.AsymptoticField MovingDomain PressureFeedback ReferenceMotion Ports
open BufferedCylinder HarmonicTransfer

theorem provide
    [Geo.CollarTheory] [Geo.RibbonTheory]
    [HarmCol] [HarmMomentTheory]
    [EpochAPI] [Moments.BeaconAPI] :
    WStep (FarApart YardLaws GridOK Dates Routes Calendar PaidOK
        Depth₁ Depth₂ LaunchLabels.AddressOK AppointmentOK SignalOK
        Repinning.Profile Safety Days
        Plate.OnScreen Plate.CurrentLaws Plate.Charges Plate.Sharp Plate.Room Plate.Static
        Plate.Signals Plate.Reserve Plate.Clear)
      (ServiceE ServiceP : ServiceK) := by
  filter_upwards with p
  intros
  refine ⟨⟨fun h => ?_⟩,
    ⟨fun fee hy => ?_, fun hy _ ht => ((Launch.plain_P hy).recorded ht).2.2⟩,
    ⟨fun fee hy hs hwa hm => ?_⟩⟩
  · have w := Launch.world_E h
    exact ⟨w, Mask.load_E h w⟩
  · have w := Launch.world_P hy fee
    exact ⟨w, Mask.load_P hy w⟩
  · have w := Launch.world_K hy fee hs hwa hm
    exact ⟨w, Mask.load_K hy w⟩

end

end PressureFeedback.PortEnvironment

end

end OAI.MathematicalPhysics.NavierStokes
