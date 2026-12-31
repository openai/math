module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Deletion.Engraving
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.BeaconRegistration.Requisition
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposureLaw
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.Report
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Tests.HighPass
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ActivationMemory.Scoreboard
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Clip
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Endpoint.Assembly
import OAI.MathematicalPhysics.NavierStokes.StableCascade.RegularStages.ActivationMemory
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Invoice
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Closing the sensing argument

Paper IV CA/GR/GC. In the reference experiment, weak recovery
through the aperture implies smallness of the weighted coordinate
(`verdict`). Thus the deterministic certificate required by
calibration holds (`certify`, our wiring step).

The gauge identification:

* Weak recovery ⇒ faint sensor readings (`Muffled.faint`).
* Prepare a hypothetical high-pass probe (`Tests.trial`) into the
  same chamber entrance, with **zero** readings by the memory estimate.
* After subtraction, even the environmental signal is uniformly small
  for the portion relevant to the detector.
* Vine response enforces a small variation in the viscosity (`hear`).
* By pose registration, this is the gauge scalar needed for extraction
  by ordinary tests.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.ShellMeasurement

open Analysis.AsymptoticField RegularStages CapsuleExposure
open scoped FastCol

/-! ## Testing the weak error -/

section
open Set Tests
open scoped ContDiff FastNormed FastVector

variable [Scale]

/-- The Glass bump is also an admissible weak test. -/
lemma taper (j : Fin 3) : Taper 0 (tip j) := by
  obtain ⟨b, hb, hj⟩ := jetNorm_descendOn (X := 𝓡) 𝓡 (g := fun _ => phi j)
    (r := 0) (a := 0) (σ := 1) isOpen_univ (by
      intro _ _ _ _ k d hd
      have hk : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
      obtain ⟨c, hc⟩ := contDiff_bc ((phi_bump j).smooth.of_le hk) (compact_phi j)
      filter_upwards [holds_le_scalePower hd c] with i hi
      rw [scalePower_zero]
      exact (hc _ trivial).weaken hi)
  simp only [Real.exp_zero] at hj
  refine ⟨b, hb.regOn, fun t ht => ?_, fun x => by rw [neg_zero, Real.exp_zero]; exact hj x trivial⟩
  exact (Rep.atSeq (tip_represents j) t).eq (hb.repOn trivial ht.rep)

/-- Weak recovery at the shell → faint response at all three tips. -/
lemma Muffled.faint [Params] [HarmonicTransfer.FarApart] {s : SensingAperture.Stops} {f : Fax.X}
    (m : Muffled s f) (hs : 0.144 ≤ s.strong) : Faint f := by
  intro j
  obtain ⟨x, w, hx, hw, cost⟩ := echo j f
  obtain ⟨k, soft, near⟩ := m x hx
  have hk := test_window soft ((taper j).mono (by separate)) (fun t ht he =>
    Session.slot ht
      ⟨le_trans (by norm_num) (tip_inside he).1.le, (tip_inside he).2.le.trans (by norm_num)⟩ hs)

  -- At this point the measurement integrand is close pointwise
  -- to the one tested in the weak estimate.
  have hm : sideFee * SensingAperture.V (-1.09) ≤ gain (-1.085) := by trop []
  refine cost.trans ((mul_le_mul_of_nonneg_left (um_stay hk (um_symm ?_)) (norm_nonneg _)).trans hm)
  rw [← map_sub]
  refine (MCad.norm_ii_le (M := SensingAperture.V (-1.09)) ?_).trans
    (by rw [sub_zero, norm_one, one_mul])
  intro t ht
  rw [MCad.sub_apply, MCad.overlay_apply, hw, ← smul_sub]
  by_cases he : tip j t = 0
  · rw [he, zero_smul, norm_zero]; exact Real.exp_nonneg _
  exact um_smul_left ((taper j).norm ht.1) (near t (tip_inside he))

end

/-! ## Through the actual chamber -/

/-- Subtract one infinitesimal probe, retaining an exact chamber call. -/
lemma sub_probe [Scale] {A B C : VS} {g : A ×ₚ B ⇝ C}
    {x : Dot A.X} {z : Dot B.X} {y L} (hg : g.Reg L)
    (h : g.At ⦗x, z⦘ y) (c : 𝓡) (e : A.X) {u} (k : g.At ((x.val, z.val), (e, 0)) u) :
    g.At ⦗(x.val, x.vel - c • e), z⦘ (y.val, y.vel - c • u.vel) := by
  refine ⟨h.ok, Prod.ext h.val ?_⟩
  rw [← k.vel]
  change g.push ⦗x, z⦘.val (x.vel - c • e, z.vel) =
    y.vel - c • g.push ⦗x, z⦘.val (e, 0)
  have hind : (x.vel - c • e, z.vel) = ⦗x, z⦘.vel - c • (e, 0) := by
    refine Prod.ext rfl ?_
    exact show z.vel = z.vel - c • (0 : B.X) by rw [smul_zero, sub_zero]
  rw [hind, ← h.vel, hg.push h.ok, map_sub, map_smul]

section
open FrameRegistration
variable [Scale] [p : Params] [Registry] [Beacon] [Score]

/-- Through session, the main feed is already in gauge coordinates. -/
lemma chamber [Ops] [TangentLaw]
    {x : Dot Input.X} {y} (h : Ops.pose.At x y)
    (h0 : x.val = 0) :
    let f := y.vel.1.1.2
    (∀ t ∈ session, f.1.1 t = resize (Registry.y x.vel.1 t)) ∧
      f.2.1.2.1 = -2 * (Beacon.beat x.vel.1).sigma := by
  have hm t : look y.vel t = Mask.bundle t (Tangent.gear x.vel t) := by
    rw [← h.vel, h0]; apply TangentLaw.look
  refine ⟨fun t ht => ?_, ?_⟩
  · refine (congrArg (fun p => p.1.1.2.1.1) (hm t)).trans ?_
    have hl : t < Tests.left := ht.2.trans (by norm_num [Tests.left])
    have hc : t < Tests.cut := ht.2.trans (by norm_num [Tests.cut])
    have he := hl.trans Tests.left_lt_one
    change Mask.cut _ _ _ (resize _ + Mask.cut _ _ _ _) = _
    have hu : 0.13 ≤ t ∧ t < Age.last :=
      ⟨le_trans (by norm_num) ht.1, he.trans Age.good.one_lt_last⟩
    have hx : ¬ (Tests.left ≤ t ∧ t < Tests.right) := fun h => hl.not_ge h.1
    simp only [Mask.cut, ite_eq_left hu, ite_eq_right hx, Tangent.wide, lag, ite_eq_right he.not_ge,
      ite_eq_right hc.not_ge, mul_zero, zero_smul, add_zero, sub_zero]
  · exact congrArg (fun p => p.1.1.2.2.1.2.1) (hm 0)

end

lemma strong [Scale] [Params] [Tests.Cuts] [Tests.Cuts.OK]
    {s : SensingAperture.Stops} (h : Tests.ti.col - Tests.margin.col ≤ s.strong) :
    0.144 ≤ s.strong := by
  refine le_trans ?_ h
  rw [← Tests.moderate_ti.col_sub Tests.moderate_margin, ← Hyper.col_ofScientific]
  exact (Hyper.moderate_ofScientific ..).col_le (Tests.moderate_ti.sub Tests.moderate_margin)
    (le_trans (by norm_num) (sub_le_sub Tests.ti_lower.le Tests.margin_tiny.le))

lemma during [Scale] [Params] {t} (ht : t ∈ session) :
    t ∈ Set.Icc (0.13399 : Hyper ℝ) 0.14301 :=
  ⟨le_trans (by norm_num) ht.1, ht.2.le.trans (by norm_num)⟩

section
variable [p : Params]
wvariable AmbientField.Report HarmonicTransfer.FarApart

/-- In the air tangent, only the narrow signal is relevant to
weather for the detector, and viscosity passes through unchanged. -/
lemma listens {r : Dot FrameRegistration.Feed.X} {w : Dot AmbientField.Wall.X} {u}
    (h : AmbientField.StageMaps.main.At ⦗r, w⦘ u) (hw : w.vel = 0)
    (hs : ∀ t ∈ session, ‖r.vel.1.1 t‖ ≤ SensingAperture.V (-1.10)) :
    u.vel.1.2.1 = r.vel.2.1.2.1 ∧ Quiet u.vel.1.1 := by
  rw [← h.vel]
  refine ⟨congrArg Prod.fst (AmbientField.Report.push _ _).viscosities, fun t ht => ?_⟩
  refine (AmbientField.Report.sky_fee _ _ t (congrArg Prod.fst hw)).trans ?_
  change _ * ‖r.vel.1.1 t‖ ≤ _
  trop [hs t ht]

wvariable AmbientField.Stage CapsuleExposure.Regular Vine
  Tests.Cuts.OK ActivationMemory.Clearing Aura.Clipped Aura.Coda

/-- Viscosity recovery, given faint entrance readings and a high-pass
approximation to the narrow input (the latter needed only during Session).
Subtract the corresponding probe and apply the Vine detector. -/
lemma hear {m f} (hv : Valid m f) (hg : Green m f.head.val)
    (hw : f.envWall.vel = 0) (hf : Faint f.enter2.vel)
    (c : 𝓡) {q : FrameRegistration.Fields} (hp : Tests.Witness 0.133 0.1433 1 q)
    (hy : ∀ t ∈ session, ‖f.feed.vel.1.1 t - c • q t‖ ≤ SensingAperture.V (-1.10)) :
    ‖f.feed.vel.2.1.2.1‖ ≤ gain (-0.05) := by
  -- Send the high-pass input. Read ds (sky) then e (entrance) and dp
  -- (all writing periods). Their base trajectory is unchanged.
  have h : ActivationMemory.Discount 0.133 0.1433 1 :=
    ⟨⟨le_rfl, le_trans (by norm_num) (Tests.tb_lower.trans ActivationMemory.tb_lt_foam).le⟩,
      fun _ => le_rfl⟩
  obtain ⟨clear, _, green⟩ := ActivationMemory.Clearing.green hv hg
  obtain ⟨ds, _, dp, _, _, air, spin, _, bill⟩ := green h hp
  obtain ⟨_, _, _, _, u, ⟨e, _, z, _, E, -, -, Z, -, -, rfl, -⟩, -, -, U, out⟩ := spin

  -- Memory notch is precisely on the entrance response: the other
  -- reports vanish on the tip interval.
  have cancel j : delta j e.vel = 0 := by
    refine (delta_congr ?_ j).trans (bill.notch j)
    have sum : dp = e.vel + z.vel + u.vel := congrArg Dot.vel out
    intro t ht
    have zero : SmTime.trace u.vel t = 0 := (Aura.Coda.writer U).vel
      (fun h => not_lt_of_ge h.1 (ht.2.trans (by norm_num)))
    have silent : SmTime.trace z.vel t = 0 := (Aura.Clipped.mainFlash Z).vel
      (fun h => not_lt_of_ge h.1 (ht.2.trans (by norm_num)))
    rw [sum, map_add, map_add, MCad.add_apply, MCad.add_apply, zero, silent, add_zero, add_zero]

  -- Subtract this probe: now even the weather is quiet, with viscosity unchanged.
  have sub := sub_probe AmbientField.Stage.mainReg hv.air c (ActivationMemory.input q).1 air
  obtain ⟨visc, quiet⟩ := listens sub hw (fun t ht => by
    change ‖(f.feed.vel.1.1 - c • q) t‖ ≤ _
    rw [MCad.sub_apply, MCad.smul_apply]
    exact hy t ht)
  change (f.sky.vel - c • ds).2.1 = f.feed.vel.2.1.2.1 - c • (0 : 𝓡) at visc
  rw [smul_zero, sub_zero] at visc
  rw [← visc]
  refine Vine.injective (sub_probe (Regular.enter _).reg hv.enter2 c ds E) ?_ quiet ?_
  · change Clear f.sky.val
    rw [clear]
    refine ⟨rfl, fun t _ => ?_⟩
    rw [map_zero, MCad.zero_apply]
  · intro j
    change ‖delta j (f.enter2.vel - c • e.vel)‖ ≤ _
    rw [map_sub, map_smul, cancel, smul_zero, sub_zero]
    exact hf j

wvariable Tests.Marker FrameRegistration.TangentLaw Plateau Activation.Pace

/-- Apply the pose gauge criterion. All estimates are on infinitesimal probes. -/
lemma verdict {m f} (hv : Valid m f) (hg : Green m f.head.val)
    (hz : f.vis = 0) :
    Recovered f.k.vel f.main.vel →
      ‖Tests.embed (Tests.extract f.k.vel)‖ ≤ Real.exp (-0.69 * p.B 900) := by
  rintro ⟨s, hs, heard, yw, yb⟩
  have hs' := strong hs
  obtain ⟨e, hp, _, ha⟩ := Tests.trial _ s hs' (yw false) yb
  refine Tests.Marker.limit f.k.vel s hs yw ?_

  obtain ⟨feed, read⟩ := chamber hv.pose ((Plateau.header hv hg).toQuiet.poseIn hv)
  change ∀ t ∈ session, f.feed.vel.1.1 t =
    FrameRegistration.resize (FrameRegistration.Registry.y f.k.vel t) at feed

  have wall : f.envWall.vel = 0 := by
    rw [Film.envWall, (hv.dry hz).tides]; rfl

  have matchδ : Set.EqOn (SmTime.trace f.enter2.vel)
      (SmTime.trace f.main.vel) (Set.Ioo 0.137 0.143) :=
    fun _ ht => (hv.mainStitch.enter
      ⟨le_trans (by norm_num) ht.1.le, ht.2.trans (by norm_num)⟩).2.symm
  -- The detector readings agree with readings of the total main
  -- report, so they're already faint from weak recovery.
  have faint : Faint f.enter2.vel := by
    intro j
    rw [delta_congr matchδ]
    exact heard.faint hs' j

  have det := hear hv hg wall faint (cpowN (p.B 899.95)) hp
    (fun t ht => by rw [feed t ht, ← FrameRegistration.resizeH_apply]; exact ha t (during ht))
  change f.feed.vel.2.1.2.1 = -2 * (FrameRegistration.Beacon.beat f.k.vel).sigma at read
  rw [read, norm_mul, norm_neg, show ‖(2 : 𝓡)‖ = 1 by trop [], one_mul] at det
  exact det.trans (by trop [])

end

/-!
## Deterministic certificate from marker detection

Paper IV CA, GC. A positive-reference shot with rank defect:

1. **Reference deletion → endpoint**. At an actual displayed aperture,
   the matrix carries anchors (including probe variation). Detection
   makes the motion signal null.
2. **Motion → probe**. Phase recovery in that displayed aperture thus
   makes the chamber signals weak.
3. **Viscosity → pose**. Invoke the gauge detector to force the
   extracted coordinates small.
-/

open SensingAperture ClampProbe

public theorem certify :
    WStep (Running PaletteLaw Layout.Sound Deletion.Colour BeaconRegistration.Watch
      Tests.Marker Tests.Cuts.OK FrameRegistration.TangentLaw AmbientField.Report
        Vine HarmonicTransfer.FarApart ActivationMemory.Clearing
      CapsuleExposure.Regular Plateau AmbientField.Stage
        Aura.Clipped Aura.Coda Activation.Pace) (: RefCert) := by
  filter_upwards
  intros
  refine ⟨fun a rank => ?_⟩
  have hp := PaletteLaw.painted (flat true)
  have hv := hp.good.frame_valid a
  have hg : Green plusRef.mode (plusRef.frame a).head.val := by
    rw [Fixture.frame, hp.good.head]
    exact hp.green
  refine (verdict hv hg (hp.good.dark hp.switch _) ?_).trans ?_
  · obtain ⟨l, hd, hl, showings⟩ := BeaconRegistration.Watch.display a
    obtain ⟨m, ψ, mir, c, light, recover⟩ := showings Endpoint.fee (Real.exp_pos _)
    obtain ⟨_, anchor⟩ := Deletion.Colour.anchors a hd
    obtain ⟨_, _, null⟩ := Endpoint.detect (K := reference.K) rfl rfl
      Layout.Sound.clustered hl anchor mir c light rank
    exact recover _ _ null
  · change _ ≤ Real.exp (- (inferInstance : Params).S 1090)
    trop []

end StableCascade.ShellMeasurement

end

end OAI.MathematicalPhysics.NavierStokes
