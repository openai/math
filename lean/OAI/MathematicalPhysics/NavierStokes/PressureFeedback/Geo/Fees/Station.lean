module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.Turn
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.Grounds
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.Split
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WindingPlacement.Panel

/-!
# Geometry at the station

* Small spatial moves, priced by spacetime jets.
* Before the station gate, we have cheap normalized frames of
  the background motion and their comparison to the new motions.
* At exposure, in the blank outer yard (force-free, yaw-blind),
  use the station's unsectioned ledger and displacement estimate
  to recover pose **and its first derivatives** at inexpensive prices.
  Mechanism: interpolate against plate **before** differentiating,
  peeling at the station's larger label width.
-/

open OAI.Analysis.AsymptoticField PlanarIsometry
open SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Geo.Fees

open Analysis.AsymptoticField MovingDomain Set Filter Function
open PressureFeedback
open scoped FastCol Matrix Matrix.Norms.Elementwise Topology FastMatrix

local notation "ST" => 𝓡 × AsymptoticVector3

variable [Scale]

/-! ## Peeling pose derivatives -/

abbrev twin (Y : SupplementaryPaths.Motion) := fun z => (Y z, MovingDomain.dot Y z)

private lemma agree_twin {Y Z : SupplementaryPaths.Motion} {x t}
    (ru : RegularAt Y (t, x)) (ry : RegularAt Z (t, x))
    (equal : (fun u => Y (u, x)) = fun u => Z (u, x)) :
    twin Y (t, x) = twin Z (t, x) :=
  Prod.ext (congrFun equal _) (by
    simp only [MovingDomain.dot]
    rw [← ru.dirDerivWithin_left, ← ry.dirDerivWithin_left, equal])

section
variable {D : Set ST} {z : ST} {Y Z : SupplementaryPaths.Motion} {r P : ℝ}
variable (rp : 0 < r) (width : ∀ i, rod r • ((0 : 𝓡), asymptoticUnitVec i) ∈ D)
include rp width

private lemma twin_slope (j : JetBound D (twin Y) z P) (i) :
    JetBound D (dh i (reel Y)) z (P / r / r) := by
  have h : JetBound D (reel Y) z (P / r) :=
    (jet_frame j.fst rp width).prod_same (jet_frame j.snd rp width)
  exact jet_dirDerivWithin h rp (width i)

private lemma gap_frame (j : JetBound D (Y - Z) z P) (yl : RegularAt Y z) (zl : RegularAt Z z) :
    JetBound D (MovingDomain.frame Y - MovingDomain.frame Z) z (P / r) := by
  refine (jet_frame j rp width).congr ?_
  filter_upwards [yl.eventually, zl.eventually] with _ hy hz using (MovingDomain.frame_sub hy hz).symm

private lemma gap_both (j : JetBound D (twin Y - twin Z) z P)
    (yl : RegularAt Y z) (zl : RegularAt Z z) :
    JetBound D (reel Y - reel Z) z (P / r) ∧
    ∀ i, JetBound D (dh i (reel Y) - dh i (reel Z)) z (P / r / r) := by
  have g : JetBound D (reel Y - reel Z) z (P / r) :=
    (gap_frame rp width j.fst yl zl).prod_same
      (gap_frame rp width j.snd (yl.cd _) (zl.cd _))
  refine ⟨g, fun i => (jet_dirDerivWithin g rp (width i)).congr ?_⟩
  filter_upwards [(regularAt_reel yl).eventually, (regularAt_reel zl).eventually] with _ hy hz using
    (hy.cdr.dirDerivWithin_sub hz.cdr _).symm

end

open Playbill Cadence ReferenceMotion Ports HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder
  (Day Hall Appointment Dates Signal)
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PolarPhase (pr)

variable [p : Params]

/-! ## Early stock -/

section

open WindingPlacement

abbrev modest := Real.exp (p.S 210.5)

private lemma stock [FarApart] {Y : ST → AsymptoticVector3} {z : ST} {d} (hd : 1 ≤ d)
    (j : JetBound (widePanel d) Y z 1) :
    ‖bar₂ d (reel Y z)‖ ≤ modest := by
  have dp := zero_lt_one.trans_le hd
  have jt : JetBound (widePanel d) (MovingDomain.dot Y) z (1 / timeW) := by
    apply jet_dirDerivWithin j (Real.exp_pos _)
    change (rod timeW * 1, rod timeW • 0) ∈ _
    rw [mul_one, smul_zero]
    constructor
    · exact (norm_rod (Real.exp_pos _)).le
    · change ‖hor 0‖ ≤ _ ∧ ‖(0 : AsymptoticVector3) 2‖ ≤ _
      simp only [map_zero, Pi.zero_apply, norm_zero]
      exact ⟨by trop [hd], by trop [hd]⟩
  have size {Y A} (k : JetBound (widePanel d) Y z A) :=
    (panel_bar k dp (inv_pos.mpr (show 0 < spaceW by tfast))
      (by rw [div_inv_eq_mul]) (by rw [div_inv_eq_mul])).norm
  exact max_le ((size j).trans (by tfast)) ((size jt).trans (by tfast))

end

/-! ## Small spatial moves -/

wvariable FarApart BufferedCylinder.Day BufferedCylinder.Hall YardLaws

variable {i : ℕ} {t : 𝓡} {x : AsymptoticVector3}

section
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]

variable {P : ℝ} {x' : AsymptoticVector3}

lemma slide {f : ST → E} (reg : RegularOn f (floor i)) (ht : t ∈ (LaunchDepth.Track.screen t1) i)
    (hx : x ∈ house) (near : ‖x' - x‖ ≤ (PolarPhase.pr 281)⁻¹)
    (pay : ∀ y ∈ house, ‖dirDerivWithin univ (0, x' - x) f (t, y)‖ ≤ P) :
    ‖f (t, x') - f (t, x)‖ ≤ P := by
  rw [show (t, x') = (t, x) + (0, x' - x) by ext <;> simp]
  apply Atlas.segment reg (op_floor i)
  intro s hs
  rw [show (t, x) + s • ((0 : 𝓡), x' - x) = (t, x + s • (x' - x)) by ext <;> simp]
  have hy := YardLaws.add hx (d := s • (x' - x)) (by trop [hs, near])
  exact ⟨⟨ht, hy⟩, pay _ hy⟩

lemma sway {f : ST → E} (reg : RegularOn f (floor i)) (ht : t ∈ (LaunchDepth.Track.screen t1) i)
    (hx : x ∈ house)
    {d r h δ} (hd : 0 < d) (hr : 0 ≤ r)
    (near : x' - x ∈ Geo.box d δ) (small : δ ≤ (PolarPhase.pr 281)⁻¹)
    (j : ∀ y ∈ house, JetBound (Geo.cone d r h) f (t, y) P)
    {gain} (hg : 0 < gain) (step : gain * δ ≤ h) :
    ‖f (t, x') - f (t, x)‖ ≤ P / gain := by
  refine slide reg ht hx (near.1.trans small) fun y hy => ?_
  exact (jet_dirDerivWithin (v := (0, x' - x)) (j y hy) hg
    ⟨by simp [hr], box_mono hd (by rwa [norm_rod hg]) (smul_box _ near)⟩).norm

end

-- Group by stage from here (like Grounds).

/-! ## Apertures and prices -/

variable {L : Chair}

section
wvariable Theatre

omit [FarApart] [YardLaws] in
private lemma twin_dist {U V : SupplementaryPaths.Motion} {P} (hx : x ∈ house)
    (h : Playbill.Near L U V t P) :
    ‖twin U (t, x) - twin V (t, x)‖ ≤ P :=
  max_le_iff.mpr (distance h hx)

/-- Ledger for a muted read in the blank outer yard. -/
abbrev booth (L : Chair) := shutter L nodeN Playbill.H (fun _ => Z)

section

omit [YardLaws]

private lemma booth_plate (L : Chair) (t) : (booth L).dirs t ⊆ ReferenceMotion.cone t 1 := by
  rintro v ⟨ht, hv⟩
  obtain ⟨ha, hb⟩ := (StressInverse.cap_le
    (show 0 < Playbill.H by tfast) (show Playbill.H ≤ Z by tfast)).mp hv
  exact ⟨ht.trans (width_rate L t).le, ha.trans (by tfast), hb.trans (by tfast)⟩

private lemma booth_aperture {b : ℚ} (load : L.dial.load ≤ PolarPhase.pr b) (t) :
    aperture b t ⊆ (booth L).dirs t := by
  rintro v ⟨ht, ha, _⟩
  refine ⟨ht.trans (reach_span load t),
    (StressInverse.cap_upper (by tfast) (by tfast) _).trans ?_⟩
  trop [ha]

private lemma booth_axes (L : Chair) (t j) :
    rod Z⁻¹ • ((0 : 𝓡), asymptoticUnitVec j) ∈ (booth L).dirs t := by
  change ‖rod _ * 0‖ ≤ L.dial.span t ∧ ‖StressInverse.cap Playbill.H Z (rod _ • _)‖ ≤ 1
  refine ⟨by simpa using ((Theatre.dial L).span_pos t).le,
    (StressInverse.cap_upper (by tfast) (by tfast) _).trans ?_⟩
  trop [norm_rod (show 0 < Z⁻¹ by tfast)]

end

omit [Day] [Hall] [Material.Farm] [YardLaws] [Theatre] in
private lemma plate_axes (t j) : rod width •
    ((0 : 𝓡), asymptoticUnitVec j) ∈ ReferenceMotion.cone t 1 := by
  have h : ‖rod width • asymptoticUnitVec j‖ ≤ width := by
    rw [norm_smul, norm_rod (by tfast), norm_asymptoticUnitVec, mul_one]
  refine ⟨?_, h, (norm_le_pi_norm _ _).trans (by simpa using h)⟩
  change ‖rod _ * 0‖ ≤ rate t
  rw [mul_zero, norm_zero]
  exact div_nonneg (reach_pos _).le (Real.exp_pos _).le

end

/-! ## Before the station gate -/

wvariable Plate.OnScreen

omit [FarApart] [YardLaws] in
lemma disk : house ⊆ LaunchLabels.Address.disk :=
  yard8_band.trans (Plate.OnScreen.front.contains.trans Plate.OnScreen.front.sub)

wvariable GridOK Depth₁ Days

omit [FarApart] [Material.Farm] [YardLaws] [JoinedLayer.Page]
  [LaunchLabels.Address] [Plate] [Plate.OnScreen] [Days] in
lemma early_depth (hi : i ≤ nodeN)
    (he : t ∈ (LaunchDepth.Track.toGate t1) nodeN) : PolarPhase.pr 420 ≤ d₁ i t :=
  GridOK.n.lo.trans (Depth₁.line.toGate hi (onDeck le_rfl) he)

section
open WindingPlacement
wvariable Routes WindingPlacement.Ready₁

abbrev still (i t x) := bar₂ (d₁ i t) (reel (uncurry (S₁ i)) (t, x))

omit [Days] [YardLaws] in
lemma still_size (hi : i ≤ nodeN) (ht : t ∈ (LaunchDepth.Track.screen t1) i)
    (he : t ∈ (LaunchDepth.Track.toGate t1) nodeN) (hx : x ∈ house) : ‖still i t x‖ ≤ modest :=
  stock (deep hi t)
    (((Ready₁.route.pathPane (onDeck hi)).at' ⟨ht.2, N_early he⟩).jet (disk hx))

wvariable BufferedCylinder.Signal Repinning.Base Return.Baseline CoupledStages.StageGeometry
variable {s : Show}

namespace Scene
variable (a : Scene L s)
include a

omit [Routes] [Ready₁] [YardLaws] [JoinedLayer.Page] [Plate.OnScreen] [Days] in
lemma early_pose (hi : i < nodeN) (ht : t ∈ (LaunchDepth.Track.screen t1) i)
    (he : t ∈ (LaunchDepth.Track.toGate t1) nodeN) (ξ) (hx : x ∈ house) :
    ‖bar₂ (d₁ i t) (reel (s.y ξ i) (t, x)) - still i t x‖ ≤ (PolarPhase.pr 410)⁻¹ := by
  have h := a.early hi t x ⟨ht, hx⟩ he (Ghost.pose x + ξ)
  rw [Show.F, taken_section, bar₂_sub] at h
  exact h.trans (by trop [early_depth hi.le he])

omit [YardLaws] [Days] in
lemma early_size (hi : i < nodeN) (ht : t ∈ (LaunchDepth.Track.screen t1) i)
    (he : t ∈ (LaunchDepth.Track.toGate t1) nodeN) (ξ) (hx : x ∈ house) :
    ‖bar₂ (d₁ i t) (reel (s.y ξ i) (t, x))‖ ≤ modest := by
  trop [a.early_pose hi ht he ξ hx, still_size hi.le ht he hx]

end Scene

end

/-! ## In the blank outer yard -/

omit [FarApart] [YardLaws] [Depth₁] [Days] in
lemma plate_reg (hi : i ≤ nodeN) : RegularOn (Plate.y i) (floor i) :=
  (Plate.OnScreen.steps (onDeck hi)).reg.mono (prod_mono Subset.rfl yard8_band)

omit [FarApart] [Depth₁] in
lemma plate_same (hi : i ≤ nodeN) (ht : t ∈ common i) (hx : x ∈ house) :
    Plate.y i =ᶠ[𝓝 (t, x)] Plate.y 0 :=
  eventually_of_mem (((Days.card (onDeck hi)).common_open.isOpen.prod op_house).mem_nhds ⟨ht, hx⟩)
    fun _ h => (Plate.OnScreen.same (onDeck hi)).2.2 ⟨h.1, yard8_band h.2⟩

wvariable Plate.Charges

omit [FarApart] [YardLaws] [LaunchLabels.Address] [Plate.OnScreen] [Depth₁] [Days] in
lemma plate (hi : i ≤ nodeN) (ht : t ∈ (LaunchDepth.Track.screen t1) i) :
    Hero (Plate.y i) house t (d₁ i t) price (rate t) width :=
  (Plate.Charges.slice (onDeck hi) (by norm_num) t ht).1

omit [FarApart] [YardLaws] [LaunchLabels.Address] [Plate.OnScreen] in
lemma plate_late (hi : i ≤ nodeN) (ht : t ∈ common t1.m) (hx : x ∈ house) :
    JetBound (ReferenceMotion.cone t 1) (twin (Plate.y i)) (t, x) price := by
  have h := plate hi (at_late hi ht)
  rw [late_depth hi ht] at h
  exact (h.position x hx).prod_same (h.velocity x hx)

wvariable Theatre BufferedCylinder.Signal Repinning.Base Return.Baseline CoupledStages.StageGeometry
variable {s : Show}

/-- Muted read at open angles set to zero (not a section). -/
abbrev muted (s : Show) := NonlinearStack.mute (s.Y nodeN)

namespace Scene
variable (a : Scene L s)
include a

omit [FarApart] [YardLaws] [JoinedLayer.Page] [Plate.OnScreen]
  [Encore] [Act] [GridOK] [Depth₁] [Days] [Plate.Charges] [Theatre] in
lemma muted_file : MovingDomain.HasLineExtensionBound (booth L) (muted s) := Filed.mute a.station

omit [FarApart] [JoinedLayer.Page] [Plate.OnScreen]
  [Encore] [Act] [GridOK] [Depth₁] [Days] [Plate.Charges] in
lemma muted_size (ht : t ∈ (LaunchDepth.Track.screen t1) nodeN) (hx : x ∈ house) :
    ‖(twin (muted s) - twin (Plate.y nodeN)) (t, x)‖ ≤ (PolarPhase.pr 429)⁻¹ := by
  let ξ := -Ghost.pose x
  have equal : (fun u => muted s (u, x)) = fun u => s.y ξ nodeN (u, x) := by
    funext u
    change s.Y nodeN (u, x, 0) = s.Y nodeN (u, x, Ghost.pose x + -Ghost.pose x)
    rw [add_neg_cancel]
  have hz := (op_floor nodeN).mem_nhds (show (t, x) ∈ floor nodeN from ⟨ht, hx⟩)
  have ru := (a.muted_file.reg (Theatre.desk_front L).sheet).regAt hz
  rw [Pi.sub_apply, agree_twin ru (a.regAt le_rfl ξ ht hx) equal]
  exact twin_dist hx (a.close ξ t ht)

/-- Interpolate the gap on a single ledger day: start with arbitrary jet bounds
on the muted motion and plate separately; reduce to real prices for the difference. -/
lemma difference (ht : t ∈ common t1.m) (hx : x ∈ house) :
    JetBound ((booth L).dirs t) (twin (muted s) - twin (Plate.y nodeN))
      (t, x) (PolarPhase.pr 429)⁻¹ := by
  have ts := at_late (i := nodeN) le_rfl ht
  have d : (booth L).OK := Theatre.desk_front L
  have h := a.muted_file
  have k : MovingDomain.HasLineExtensionBound (booth L) (MovingDomain.dot (muted s)) := h.cd d.sheet _
  obtain ⟨B, g⟩ : MovingDomain.HasLineExtensionBound (booth L)
    (twin (muted s)) := (h.loan.prod k.loan).filed
  have pr₀ := plate_reg (i := nodeN) le_rfl
  refine ((g.reg d.sheet).sub (pr₀.prod (pr₀.timeDot (op_floor _)))).interp
    d.open_dom (fun _ h => h.1) (d.thick_day ts).step (B := max B price) ?_
      (fun z hz => a.muted_size hz.1.1 hz.1.2) _ (d.day_mem ⟨ts, hx⟩)
  rintro ⟨u, x⟩ hu
  have up := (Days.card le_rfl).common_stable ht (hu.2.trans (width_rate L t).le)
  refine ((g.day t).cjet_day d ts hu).sub
    ((plate_late le_rfl up hu.1.2).mono_set ?_)
  rw [← d.dirs_eq ts hu.2]
  exact booth_plate _ _

lemma station_gap (hi : i ≤ nodeN) (ξ) (ht : t ∈ common t1.m)
    (hx : x ∈ house \ yard L.edge) :
    JetBound ((booth L).dirs t) (twin (s.y ξ i) - twin (Plate.y 0)) (t, x) (PolarPhase.pr 429)⁻¹ := by
  have common_n := Days.nest (onDeck (i := nodeN) le_rfl) le_rfl ht
  have e : Here i nodeN t := ⟨hi, le_rfl, at_late hi ht, .inr common_n⟩
  have eg : s.y ξ i =ᶠ[𝓝 (t, x)] muted s := by
    refine (a.sync e ξ hx.1).trans ?_
    have op := (LaunchDepth.Track.open_screen t1 nodeN).isOpen.prod
      (op_house.sdiff (YardLaws.isClopen L.edge).isClosed)
    filter_upwards [op.mem_nhds (x := (t, x)) ⟨e.at_j, hx⟩] with z hz
    exact a.blind le_rfl z.1 z.2 ⟨hz.1, hz.2.1⟩ _ _ (.inr hz.2.2)
  have ep := (plate_same le_rfl common_n hx.1).symm
  exact (a.difference ht hx.1).congr
    ((eg.prodMk (MovingDomain.eventually_dot eg)).sub (ep.prodMk (MovingDomain.eventually_dot ep)))

lemma end_piece {b} (load : L.dial.load ≤ PolarPhase.pr b) (hi : i ≤ nodeN) (ξ)
    (ht : t ∈ common t1.m) (hx : x ∈ house \ yard L.edge) :
    Ferrule b (s.y ξ i) t x := by
  have ap := booth_aperture load t
  have hp := plate_late (Nat.zero_le _) ht hx.1
  have hz : (t, x) ∈ floor i := ⟨at_late hi ht, hx.1⟩
  have both := gap_both (by tfast) (booth_axes L t) (a.station_gap hi ξ ht hx)
    (a.regAt hi ξ hz.1 hz.2) hp.fst.reg
  refine { pose := (both.1.mono_set ap).mono (by tfast)
           first := ?_
           blank := ?_ }
  · intro j
    have f := twin_slope (by tfast) (plate_axes t) hp j
    rw [← sub_add_cancel (dh j (reel (s.y ξ i))) (dh j (reel (Plate.y 0)))]
    exact (((both.2 j).add (f.mono_set (booth_plate _ _))).mono_set ap).mono (by tfast)
  · apply Fees.spin_eq ((a.move hi ξ).vol _ hz)
    rw [Matrix.mulVec_zero]
    by_contra hn
    exact hx.2 ((a.motion hi ξ).inside hz hn).2

lemma ferrule [BufferedCylinder.Dates] {b}
    (load : L.dial.load ≤ PolarPhase.pr b) (hi : i ≤ nodeN) (ξ) :
    ∀ t ∈ exposure, ∀ x ∈ house \ yard L.edge, Ferrule b (s.y ξ i) t x := by
  intro t ht x hx
  exact a.end_piece load hi ξ (exposure_subset_common le_rfl ht) hx

end Scene
end PressureFeedback.Geo.Fees

end

end OAI.MathematicalPhysics.NavierStokes
