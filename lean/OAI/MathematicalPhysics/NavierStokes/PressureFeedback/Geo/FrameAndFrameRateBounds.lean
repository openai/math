module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Show
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.Fees.Station
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PhaseKit
import OAI.Analysis.AsymptoticField.MovingDomain.MatrixBoundsOnArcs
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Emulsion
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.WideAngularSheet
import OAI.Analysis.AsymptoticField.MovingDomain.KernelSeparationPaths
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.Split
import OAI.Analysis.AsymptoticField.DifferentiatedBounds
import OAI.Analysis.AsymptoticField.Tropical.Matrix
import OAI.Analysis.AsymptoticField.Length
import OAI.Analysis.AsymptoticField.MatrixNorm
import OAI.Analysis.AsymptoticField.MatrixJet


open OAI.Analysis.AsymptoticField GaugeSpace
open SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.Geo.Fees

open Analysis.AsymptoticField MovingDomain Set Filter Function
open PressureFeedback
open DifferentialLayer (Defo)
open scoped FastCol Matrix Matrix.Norms.Elementwise Topology FastMatrix

local notation "Pose" => DifferentialLayer.Defo 𝓡

namespace Finale
open HarmonicTransfer Geo.Final
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PolarPhase (pr)
variable [Scale]

/-! ## Algebra and arc tolerance -/

section

lemma fare_col {F : 𝓡 → Pose} {P} (h : Fare F P) (i) :
    Fare (fun z => col₂ i (F z)) P :=
  ((h.fst.mulVec (.const ..)).prod (h.snd.mulVec (.const ..))).mono (by simp [norm_asymptoticUnitVec])

variable [p : Params] [FarApart]

abbrev Z := bp 2.02
abbrev H := PolarPhase.pr 350
abbrev G := PolarPhase.pr 354.1
abbrev error := (PolarPhase.pr 464)⁻¹
abbrev PremiumArc (F) := Final.Arcs F H Z Finale.G

-- The leading frame needn't have determinant 1 by hypothesis; use
-- proximity to the actual frame to ensure a unit determinant in norm.
private lemma near_det {M N : AsymptoticMatrix3} (hm : ‖M‖ ≤ Z)
    (e : ‖N - M‖ ≤ Finale.error) (hn : N.det = 1) :
    ‖M.det‖ = 1 := by
  have g : ‖N.det‖ = 1 := by rw [hn, norm_one]
  trop [Tropical.MatRules.det_sub N M, hm, e, g]

-- Perturbing G * g⁻¹ to F * f⁻¹ along a temporal arc.
-- Used to transfer grad and sector; for sector take a constant denominator.
private lemma ratio {F G f g : 𝓡 → AsymptoticMatrix3}
    (a : Fare g Z)
    (d : ∀ z ∈ MovingDomain.slit, (f z).det = 1)
    (e : Fare (fun z => f z - g z) Finale.error)
    (E : Fare (fun z => F z - G z) Finale.error)
    (q : Fare (fun z => G z * (g z)⁻¹) Z) :
    Fare (fun z => F z * (f z)⁻¹ - G z * (g z)⁻¹) (PolarPhase.pr 463)⁻¹ := by
  have u : Fare f Z :=
    (e.carry a).mono (by trop [])
  have i : Fare (fun z => (f z)⁻¹) (Z ^ 2) :=
    u.inv_unit_det d
  refine (((E.sub (q.matMul e)).matMul i).mono (by trop [])).congr ?_
  intro z hz
  dsimp
  have dg := near_det (a.bound hz) (e.bound hz) (d z hz)
  have dg : (g z).det ≠ 0 := norm_pos_iff.mp (dg.symm ▸ zero_lt_one)
  rw [mul_sub, Matrix.nonsing_inv_mul_cancel_right (g z) _ dg.isUnit,
    sub_sub_sub_cancel_right, sub_mul,
    Matrix.mul_nonsing_inv_cancel_right (f z) _ (by simp [d z hz])]

private lemma sector {g f : 𝓡 → AsymptoticMatrix3} {h h'}
    (a : Fare g Z)
    (e : Fare (fun z => f z - g z) Finale.error)
    (df : (f 0).det = 1)
    (s : Sector g h)
    (one : h ≤ 1) (hh : h ≤ h') (hp : (PolarPhase.pr 463)⁻¹ ≤ h') : Sector f h' := by
  have o := MovingDomain.zero_mem_slit
  have h := ratio ((LineExtensionBound.const ..).mono (a.bound o)) (fun _ _ => df)
    ((LineExtensionBound.const ..).mono (e.bound o)) e ((s.relative one).mono (by tfast))
  obtain ⟨M, m, u⟩ := s
  refine ⟨M, m, ((h.add u).mono (max_le hp hh)).congr ?_⟩
  intro z _
  dsimp
  abel

/-- The `Quote`'s full-width temporal arc estimates also hold for the
actual pose, with only small changes in prices. -/
lemma upgrade {f g : 𝓡 → Pose} {h h'}
    (q : Arcs g (PolarPhase.pr 349.9) Z (PolarPhase.pr 354) h)
    (e : Fare (fun z => f z - g z) Finale.error)
    (d : ∀ z ∈ MovingDomain.slit, (f z).1.det = 1)
    (one : h ≤ 1) (hh : h ≤ h') (hp : (PolarPhase.pr 463)⁻¹ ≤ h') : PremiumArc f h' := by
  have o := MovingDomain.zero_mem_slit
  have a : Fare f Z :=
    (e.carry q.both).mono (by trop [])
  refine ⟨a, ?_, ?_, ?_, sector q.both.fst e.fst (d _ o) q.sector one hh hp⟩
  · intro j hj
    refine (((fare_col e j).add (q.horiz _ hj)).mono (by trop [])).congr ?_
    intro z _; simp [col₂_sub]
  · have p : ‖(f 0).1 - (g 0).1‖ ≤ Finale.error := e.fst.bound o
    trop [q.transverse, wedge_sub (f 0).1 (g 0).1, p, a.fst.bound o, q.both.fst.bound o]
  · have δ := ratio q.both.fst d e.fst e.snd (q.grad.mono (by tfast))
    exact (δ.carry q.grad).mono (by trop [])

/-- Single-frame state (on the normalized pair). -/
structure State (M : Pose) : Prop where
  det : M.1.det = 1
  both : ‖M‖ ≤ Z
  hor : ∀ i, i ≠ 2 → ‖M.1 *ᵥ asymptoticUnitVec i‖ ≤ Finale.H
  wedge : H⁻¹ ≤ ‖wedge M.1‖
  grad : ‖M.2 * M.1⁻¹‖ ≤ Finale.G

variable {M N : Pose} {d : ℝ}

omit [FarApart] in
lemma state_zero {f h} (a : PremiumArc f h) (d : (f 0).1.det = 1) : Finale.State (f 0) where
  det := d
  both := a.both.bound MovingDomain.zero_mem_slit
  hor i hi := (a.horiz i hi).fst.bound MovingDomain.zero_mem_slit
  wedge := a.transverse
  grad := a.grad.bound MovingDomain.zero_mem_slit

lemma small_state (d : M.1.det = 1) (h : ‖M‖ ≤ Finale.H) : Finale.State M where
  det := d
  both := h.trans (by tfast)
  hor i _ := by trop [h]
  wedge := by trop [wedge_low d, h]
  grad := by
    trop [inv_sq_le d ((norm_fst_le _).trans h), h]

lemma State.tang (m : Finale.State (bar₂ d M)) (hd : 0 < d) : Tang M.1 d Finale.G where
  pos := hd
  col i hi := by
    rw [le_div_iff₀' hd, ← norm_rod hd, ← norm_smul, ← plane_col _ _ hi]
    exact (m.hor i hi).trans (by tfast)
  cross := by
    have w : H⁻¹ ≤ ‖Geo.wedge (bar d M.1)‖ := m.wedge
    rw [wedge_bar hd] at w
    change _ ≤ ‖Geo.wedge M.1‖
    trop [hd, w]

/-- Cap discrepancy, on normalized frames. -/
def Small (M : Pose) :=
  ‖M‖ ≤ bp (-0.045) ∧ ∀ i, i ≠ 2 → ‖col₂ i M‖ ≤ bp (-2.065)

lemma Small.of_small (h : ‖M‖ ≤ bp (-2.065)) : Small M :=
  ⟨h.trans (by tfast), fun _ _ => (norm_col₂ ..).trans h⟩

omit [FarApart] in
lemma Small.symm (h : Small (M - N)) : Small (N - M) := by
  simp only [Small, col₂_sub] at h ⊢
  exact ⟨um_symm h.1, fun i hi => um_symm (h.2 i hi)⟩

omit [FarApart] in
lemma Small.trans {P : Pose} (h : Small (M - N)) (k : Small (N - P)) : Small (M - P) := by
  simp only [Small, col₂_sub] at h k ⊢
  exact ⟨um_trans h.1 k.1, fun i hi => um_trans (h.2 i hi) (k.2 i hi)⟩

lemma State.relative (m : Finale.State M) (e : Small N) :
    ‖N.1 * M.1⁻¹‖ ≤ (PolarPhase.pr 355)⁻¹ := by
  -- Balance by a further change of depth in the gauge to nearly
  -- equalize the horizontal and vertical costs of M.
  -- Horizontal bounds: M costs about 0 (in powers of B), N costs
  -- −2.065. Vertical: 2.02, −0.045. So add 0.674 horizontally
  -- and subtract twice that vertically. The inverse now costs
  -- ≤ 1.35 by volume; the error still gains 1.39.
  have pos : 0 < bp 0.674 := by tfast
  have a : ‖bar (bp 0.674) M.1‖ ≤ bp 0.675 := by
    rw [Atlas.norm_bar pos]
    trop [Atlas.norm_columns_H.mpr m.hor, m.both, Atlas.norm_V]
  have b : ‖bar (bp 0.674) N.1‖ ≤ bp (-1.39) := by
    have h : ‖N.1 * Atlas.H‖ ≤ bp (-2.065) :=
      Atlas.norm_columns_H.mpr fun i hi => (norm_fst_le _).trans (e.2 i hi)
    rw [Atlas.norm_bar pos]
    trop [h, e.1, Atlas.norm_V]
  rw [← bar_ratio (bp 0.674)]
  trop [b, inv_sq_le ((det_bar ..).trans m.det) a]

lemma state_close (m : Finale.State (bar₂ d M))
    (e : Small (bar₂ d M - bar₂ d N)) : Close d M N := by
  constructor
  · rw [bar₂_sub]
    exact e.symm.1
  · rw [← bar_ratio d, bar, sub_mul]
    exact m.relative (N := bar₂ d N - bar₂ d M) e.symm

lemma premium_cheap {f h} (a : Fare f H)
    (d : ∀ z ∈ MovingDomain.slit, (f z).1.det = 1)
      (s : Sector (fun z => (f z).1) h) : PremiumArc f h := by
  have i : Fare (fun z => (f z).1⁻¹) (H ^ 2) :=
    a.fst.inv_unit_det d
  exact ⟨a.mono (by tfast), fun i _ => fare_col a i,
    (small_state (d 0 MovingDomain.zero_mem_slit) (a.bound MovingDomain.zero_mem_slit)).wedge,
    (a.snd.matMul i).mono (by tfast), s⟩

omit [FarApart] in
lemma premium_tangent {f h} (a : PremiumArc f h) {u : AsymptoticVector3} (hu : u 2 = 0) :
    Fare (fun z => (f z).1 *ᵥ u) (‖u‖ * H) := by
  have hor i (hi : i ≠ 2) := (LineExtensionBound.const _ (u i)).smul (a.horiz _ hi).fst
  exact (((hor 0 (by decide)).add (hor 1 (by decide))).mono
    (by trop [norm_le_pi_norm u 0, norm_le_pi_norm u 1])).congr fun _ _ => Tang.duo _ hu

end

lemma zero_mild : Mild 0 := by
  intro c hc v
  rw [Matrix.zero_mulVec, clen_zero]
  exact mul_nonneg (by rw [← fixed_zero, fixed_le]; linarith) (clen_nonneg _)

section
variable [p : Params] [FarApart]

abbrev whitePrice := PolarPhase.pr 300
abbrev zoom := rod (PolarPhase.pr 315)

lemma zoom_norm : ‖zoom‖ = PolarPhase.pr 315 := norm_rod (by tfast)

-- Sector with zero linear term provided we have cheap *and slow*
-- arcs, as in the white case of `arcs` later.
lemma pale {F : 𝓡 → Pose} {h}
    (d : ∀ z ∈ MovingDomain.slit, (F z).1.det = 1)
    (hp : (PolarPhase.pr 310)⁻¹ ≤ h)
    (b : Fare F Finale.whitePrice)
    (e : Fare (fun z => F z - F 0) (Finale.whitePrice / ‖zoom‖)) : PremiumArc F h := by
  refine premium_cheap (b.mono (by tfast)) d ⟨0, zero_mild, ?_⟩
  have v := d 0 MovingDomain.zero_mem_slit
  refine ((e.fst.matMul (LineExtensionBound.const _ (F 0).1⁻¹)).mono ?_).congr ?_
  · trop [hp, zoom_norm, inv_sq_le v (b.fst.bound MovingDomain.zero_mem_slit)]
  · intro z _
    dsimp
    rw [smul_zero, sub_zero, sub_mul, mul_inv_of_det_one v]

end

/-! ## Paying stations, recovery -/

open Playbill Cadence ReferenceMotion Ports
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder (Dates)

-- Group world parameters approximately by stage.

variable [p : Params]

open FinalID
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PolarPhase (pAngles)

variable {i : ℕ} {t w z : 𝓡} {x : AsymptoticVector3}

wvariable FarApart GridOK Routes Depth₁ Days Theatre

omit [FarApart] [Routes] [Depth₁] [JoinedLayer.Page] [Days] [Material.Farm] [Theatre] in
lemma prior (hi : i ≤ station) : i < nodeN := hi.trans_lt GridOK.star_n
omit [FarApart] [Routes] [Depth₁] [JoinedLayer.Page] [Days] [Material.Farm] [Theatre] in
lemma star (hi : i ≤ station) : i ≤ nodeN := (prior hi).le

abbrev white := LaunchDepth.Track.toGate t1 nodeN

omit [FarApart] [Depth₁] [JoinedLayer.Page] [Days] [Material.Farm] [Theatre] in
lemma pieces (hi : i ≤ station) (ht : t ∈ (LaunchDepth.Track.screen t1) i) :
    Here i station t ∨ t ∈ white :=
  (split hi Nstar ht).imp_right fun e => Routes.routes₁.to_mono Nstar (onDeck le_rfl) e.2

omit [JoinedLayer.Page] [Days] [Material.Farm] [Theatre] in
/-- Very deep means white; white means deep enough (`early_depth`). -/
lemma deep_white (hi : i ≤ station) (hd : PolarPhase.pr 490 ≤ d₁ i t) : t ∈ white := by
  refine (Routes.routes₁.split _ _).resolve_right fun he => ?_
  have b := (Depth₁.line.suffixBand (onDeck (star hi)) (onDeck le_rfl) he).trans GridOK.n.hi
  exact (hd.trans b).not_gt (by tfast)

omit [FarApart] [Encore] [Act] [GridOK] [Routes] [Depth₁] [JoinedLayer.Page] [Days] in
lemma dial_ok : dial.OK := Theatre.dial _
omit [Routes] [Depth₁] [JoinedLayer.Page] [Days] in
lemma sub_duo : dial.width t ⊆ duo.dial.width t :=
  PortEnvironment.Launch.stepP.width (Theatre.dial duo) t

omit [Encore] [Act] [GridOK] [Routes] [Depth₁] [JoinedLayer.Page] [Days] in
lemma shift_bound (hw : w ∈ dial.width t)
    (hz : z ∈ MovingDomain.slit) : ‖t + z * w - t‖ ≤ rate t := by
  rw [add_sub_cancel_left, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (MovingDomain.norm_le_of_slit hz)).trans
    ((dial_ok.norm_le hw).trans (width_rate _ t).le)

omit [Routes] [Depth₁] in
lemma shift (hi : i ≤ station) (ht : t ∈ (LaunchDepth.Track.screen t1) i)
    (hw : w ∈ dial.width t) (hz : z ∈ MovingDomain.slit) :
      t + z * w ∈ (LaunchDepth.Track.screen t1) i :=
  scr_near (star hi) ht (shift_bound hw hz)

/-! ### Projection conventions -/

variable [FinalID]

-- ξ: P-angle offset, θ: free P angle. f: Duo show.
-- yP section, YP with P angles free. In taking the pose
-- (reel or taken), always differentiate on the section.
abbrev single (i t ξ x) := bar₂ (d₁ i t) (reel (f.yP ξ i) (t, x))
abbrev yawed (i t x θ) := bar₂ (d₁ i t) (taken pose (f.YP i) (t, x, θ))
abbrev arc (i t) (w : 𝓡) (ξ x) := fun z : 𝓡 => bar₂ (d₁ i t) (reel (f.yP ξ i) (t + z * w, x))

omit [FarApart] [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act]
  [GridOK] [Routes] [Depth₁] [JoinedLayer.Page] [Days] [Material.Farm] [Theatre] in
lemma at_section (i t x ξ) :
    taken pose (f.YP i) (t, x, pose x + ξ) = reel (f.yP ξ i) (t, x) := by
  rw [taken_section, Show.sample_YP]

omit [FarApart] [Encore] [Act] [GridOK] [Routes] [Depth₁]
  [JoinedLayer.Page] [Days] [Material.Farm] [Theatre] in
lemma deangle (i t x θ) : yawed i t x θ = single i t (θ - pose x) x := by
  rw [yawed, taken, Show.sample_YP]

omit [FarApart] [Encore] [Act] [GridOK] [Routes] [Depth₁]
  [JoinedLayer.Page] [Days] [Material.Farm] [Theatre] in
lemma arc_zero (i t w ξ x) : arc i t w ξ x 0 = single i t ξ x := by simp [arc, single]

wvariable Premiered YardLaws

omit [FarApart] [Encore] [Act] [GridOK] [Routes] [Depth₁]
  [JoinedLayer.Page] [Days] [Theatre] [YardLaws] in
lemma stage : Scene duo f := ⟨Premiered.finale.toStaged, .inr rfl⟩

omit [FarApart] [Routes] [Theatre] in
lemma same_single (h : Here i station t) (ξ) (hx : x ∈ house) :
    single i t ξ x = single station t ξ x := by
  unfold single Show.yP
  rw [h.depth, stage.same h _ hx]

omit [Routes] in
lemma same_arc (h : Here i station t) (hw : w ∈ dial.width t) (ξ) (hx : x ∈ house) :
    EqOn (arc i t w ξ x) (arc station t w ξ x) MovingDomain.slit := by
  intro z hz
  unfold arc Show.yP
  rw [h.depth, stage.same (h.stable (shift_bound hw hz)) _ hx]

omit [YardLaws] [FarApart] [Routes] [Depth₁] [JoinedLayer.Page] [Days] [Theatre] in
lemma vol (hi : i ≤ station) (ht : t ∈ (LaunchDepth.Track.screen t1) i) (ξ) (hx : x ∈ house) (d) :
    (bar₂ d (reel (f.yP ξ i) (t, x))).1.det = 1 :=
  (det_bar ..).trans (stage.det (star hi) (PolarPhase.pAngles ξ) ht hx)

omit [YardLaws] [Routes] [Depth₁] in
lemma arc_vol (hi : i ≤ station) (ht : t ∈ (LaunchDepth.Track.screen t1) i) (hw : w ∈ dial.width t)
    (ξ) (hx : x ∈ house) :
    ∀ z ∈ MovingDomain.slit, (arc i t w ξ x z).1.det = 1 :=
  fun _ hz => vol hi (shift hi ht hw hz) _ hx _

/-! ### Station arcs -/

structure Gauge (h : ℝ) : Prop where
  lt : h < 1
  cushion : (PolarPhase.pr 310)⁻¹ ≤ h
  arcs : ∀ t ∈ (LaunchDepth.Track.screen t1) station, ∀ w ∈ dial.width t, ∀ ξ, ∀ x ∈ house,
    PremiumArc (arc station t w ξ x) h

variable [Quoted]

-- One h < 1 for all the station arcs; take with cushion for
-- the white arcs as well.
omit [YardLaws] [Routes] [Depth₁] in
lemma gauge : ∃ h, Gauge h := by
  obtain ⟨L, q, e⟩ := Quoted.priced
  obtain ⟨k, hk, q⟩ := q.arcs
  refine ⟨max k (PolarPhase.pr 310)⁻¹, max_lt hk (by tfast), le_max_right .., ?_⟩
  intro t ht w hw ξ x hx
  refine upgrade (q t ht w hw x hx (pose x + ξ)) ?_
    (arc_vol le_rfl ht hw _ hx) hk.le (le_max_left ..) (le_max_of_le_right (by tfast))
  have h := e t ht w hw x hx (pose x + ξ)
  simp only [Pi.sub_apply, at_section, bar₂_sub] at h
  exact h

omit [YardLaws] [Routes] [Depth₁] in
lemma station_state (ht : t ∈ (LaunchDepth.Track.screen t1) station) (ξ) (hx : x ∈ house) :
    Finale.State (single station t ξ x) := by
  obtain ⟨_, g⟩ := gauge
  have hw : 0 ∈ dial.width t := zero_width _ _
  rw [← arc_zero station t 0]
  exact state_zero (g.arcs t ht 0 hw ξ x hx) (arc_vol le_rfl ht hw ξ hx _ MovingDomain.zero_mem_slit)

/-! ### Real sizes -/

wvariable Plate.OnScreen WindingPlacement.Ready₁ BufferedCylinder.Dates

omit [Quoted] [Dates] [Days] [Theatre] [YardLaws] in
lemma modest_white (hi : i ≤ station) (ht : t ∈ (LaunchDepth.Track.screen t1) i) (he : t ∈ white)
    (ξ) (hx : x ∈ house) : ‖single i t ξ x‖ ≤ modest :=
  stage.early_size (prior hi) ht he (PolarPhase.pAngles ξ) hx

section

omit [Dates]

lemma current (hi : i ≤ station) (ht : t ∈ (LaunchDepth.Track.screen t1) i) (ξ) (hx : x ∈ house) :
    Finale.State (single i t ξ x) := by
  rcases pieces hi ht with h | he
  · rw [same_single h ξ hx]
    exact station_state h.at_j ξ hx
  · exact small_state (vol hi ht ξ hx _) ((modest_white hi ht he ξ hx).trans (by tfast))

lemma tangent (hi : i ≤ station) (ht : t ∈ (LaunchDepth.Track.screen t1) i) (ξ) (hx : x ∈ house) :
    Tang (MovingDomain.frame (f.yP ξ i) (t, x)) (d₁ i t) Finale.G :=
  (Finale.current hi ht ξ hx).tang (deep_pos (star hi) t)

lemma grad (hi : i ≤ station) (ht : t ∈ (LaunchDepth.Track.screen t1) i) (ξ) (hx : x ∈ house) :
    ‖strain (f.yP ξ i) (t, x)‖ ≤ Finale.G := by
  rw [strain_eq _ (d₁ i t)]
  exact (Finale.current hi ht ξ hx).grad

end

/-- Static planar spin seed, each section. -/
abbrev root (ξ) := seed duo f (PolarPhase.pAngles ξ)
omit [FarApart] [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act] [GridOK]
  [Routes] [Depth₁] [JoinedLayer.Page] [Days] [Material.Farm] [Theatre] [Plate]
  [LaunchLabels.Address] [BufferedCylinder.Signal] [Repinning.Base] [Return.Baseline] [GhostID]
  [Premiered] [YardLaws] [Quoted] [Plate.OnScreen] [WindingPlacement.Ready₁] [Dates] in
lemma flat (ξ x) : Finale.root ξ x 2 = 0 := SupplementaryPaths.spin_up _ _

omit [Quoted] [Plate.OnScreen] [WindingPlacement.Ready₁] [Dates] [YardLaws]
  [FarApart] [Routes] [Depth₁] [JoinedLayer.Page] [Days] [Theatre] in
lemma carried (hi : i ≤ station) (ht : t ∈ (LaunchDepth.Track.screen t1) i) (ξ) (hx : x ∈ house) :
    vortex (f.yP ξ i) (t, x) = MovingDomain.frame (f.yP ξ i) (t, x) *ᵥ Finale.root ξ x :=
  stage.cauchy (star hi) _ ht hx

lemma root_cost (ξ) (hx : x ∈ house) : ‖Finale.root ξ x‖ ≤ PolarPhase.pr 354.4 := by
  have ht := at_late Nstar late_one
  have low := (tangent le_rfl ht ξ hx).lower (by tfast) (Finale.flat ξ x)
  have upper : ‖vortex (f.yP ξ station) (1, x)‖ ≤ G :=
    (norm_axial_le _).trans (grad le_rfl ht ξ hx)
  rw [late_depth Nstar late_one, ← carried le_rfl ht ξ hx] at low
  trop [low, upper]

lemma vortex_cost (hi : i ≤ station) (ht : t ∈ (LaunchDepth.Track.screen t1) i) (ξ) (hx : x ∈ house) :
    ‖vortex (f.yP ξ i) (t, x)‖ ≤ PolarPhase.pr 354.5 / d₁ i t := by
  rw [carried hi ht ξ hx]
  exact (Tang.upper' (tangent hi ht ξ hx).col (Finale.flat ξ x)).trans
    (by trop [Finale.root_cost ξ hx, deep (star hi) t])

omit [Quoted] [Plate.OnScreen] [WindingPlacement.Ready₁] [Dates] [YardLaws]
  [FarApart] [Routes] [Depth₁] [JoinedLayer.Page] [Days] [Theatre] in
lemma lifted (hi : i ≤ station) (ξ) : MovingDomain.Move (floor i) (f.yP ξ i) :=
  stage.move (star hi) _

omit [Dates] in
lemma span {s} (hi : i ≤ station) (ξ)
    (hs : s ∈ (LaunchDepth.Track.screen t1) i)
      (ht : t ∈ (LaunchDepth.Track.screen t1) i) (hst : s ≤ t) (hx : x ∈ house) :
    Span (fun u => MovingDomain.frame (f.yP ξ i) (u, x))
      (d₁ i) Finale.G (LaunchDepth.Track.screen t1 i) s t := by
  have sub : uIcc s t ⊆ (LaunchDepth.Track.screen t1) i :=
    (LaunchDepth.Track.ord_screen t1 i).uIcc_subset hs ht
  have one : 1 ≤ Finale.G := by tfast
  have a := lifted hi ξ
  refine ⟨one, (LaunchDepth.Track.open_screen t1 i).isOpen,
    (a.reg.frame (op_floor i)).comp (.prod .id (.const _)) (fun _ hu => ⟨hu, hx⟩), sub,
    by trop [norm_hours hs.1, norm_hours ht.1], ?_,
    fun _ hu => a.vol _ ⟨sub hu, hx⟩, fun _ hu => tangent hi (sub hu) ξ hx, ?_⟩
  · rw [uIcc_of_le hst]
    intro u hu
    exact (Depth₁.anti _ hu.1).trans (le_mul_of_one_le_left (deep_pos (star hi) s).le one)
  · intro u hu
    have reg := a.regAt (p := (u, x)) ⟨sub hu, hx⟩
    rw [reg.frame.dirDerivWithin_left, MovingDomain.dirDerivWithin_frame reg]
    exact grad hi (sub hu) ξ hx

/-! ### Temporal recovery -/

wvariable Semiplay Calendar Repinning.Weather Plate.Room Plate.Clear
variable [RebootTheory]

omit [Quoted] [Plate.OnScreen] [WindingPlacement.Ready₁] [Dates] [Calendar]
  [Repinning.Weather] [Plate.Room] [Plate.Clear] [RebootTheory] [FarApart] [Encore]
  [Act] [GridOK] [Routes] [Depth₁] [JoinedLayer.Page] [Days] [Theatre] [YardLaws] in
lemma viewed : DuoView f := Semiplay.duo stage.toStaged

omit [RP.BannerID] [Semiplay] [Plate.Room] [Plate.Clear] in
/-- Cheap jets at white times via large depth suppressing vorticity. -/
lemma recover (hi : i ≤ station) (ht : t ∈ (LaunchDepth.Track.screen t1) i) (he : t ∈ white) (ξ) :
    Catch (f.yP ξ i) house t lowTime lowPrice :=
  stage.low (star hi) ht he fun _ hu same _ hx =>
    (vortex_cost hi hu ξ hx).trans (by trop [same, early_depth (star hi) he])

lemma slice (hi : i ≤ station) (ξ)
    (ht : t ∈ (LaunchDepth.Track.screen t1) i) : Slice (f.yP ξ i) i t := by
  have hi' := star hi
  obtain ⟨c, he, b⟩ := stage.honors viewed.toView hi' (PolarPhase.pAngles ξ) (PolarPhase.pr 354.5)
    (T := PolarPhase.pr 355) (P := PolarPhase.pr 361) (w := space)
    (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> tfast)
    (fun _ ht _ hx => vortex_cost hi ht ξ hx)
    (fun _ ht _ hx => (current hi ht ξ hx).both.trans (by tfast)) ht
  refine ⟨he, b, c, ?_, stage.keeps hi' _ ht, ?_, ?_⟩
  · intro x hx
    rw [Show.yP, stage.spin_eq hi' _ ht hx]
    exact root_cost ξ hx
  · intro x hx
    have e := distance (stage.near hi' (PolarPhase.pAngles ξ) t ht) hx
    have s : (PolarPhase.pr 400)⁻¹ / d₁ i t ≤ (PolarPhase.pr 390)⁻¹ / d₁ i t := by trop [deep hi' t]
    exact ⟨e.1.trans s, e.2.trans s⟩
  · intro hd
    have he := deep_white hi hd
    exact ⟨recover hi ht he ξ, fun _ hx => (modest_white hi ht he ξ hx).trans (by tfast)⟩

/-! ### Arcs across paths -/

-- White times: first jets (all orders) of pose from Catch, then
-- we can zoom in. Catch pays frame relative to the base at cost 1,
-- hence for any gauge we get gauged frame jets at the base frame
-- price. Here use cheap white size on this path.
section

omit [RP.BannerID] [Semiplay] [Plate.Room] [Plate.Clear]

lemma white_jet (hi : i ≤ station) (ht : t ∈ (LaunchDepth.Track.screen t1) i) (he : t ∈ white)
    (ξ) (hx : x ∈ house) :
    JetBound {s | ‖s‖ ≤ lowTime}
      (fun s => bar₂ (d₁ i t) (reel (f.yP ξ i) (s, x))) t Finale.whitePrice := by
  have a := lifted hi ξ
  let M := fb (f.yP ξ i) (d₁ i t)
  have small : ‖M (t, x)‖ ≤ modest := (norm_fst_le _).trans (modest_white hi ht he ξ hx)
  have c := recover hi ht he ξ
  have j : JetBound {s | ‖s‖ ≤ lowTime} (fun s => M (s, x)) t modest :=
    (c.frame_mul (q := (t, x)) hx (a.vol _ ⟨ht, hx⟩) (scale _)).mono small
  refine ((j.prod ((c.grad x hx).matMul j)).mono (by trop [])).congr ?_
  filter_upwards [(LaunchDepth.Track.open_screen t1 i).isOpen.mem_nhds ht] with s hs
  rw [strain_fb (a.det (s, x) ⟨hs, hx⟩)]
  rfl

lemma arcs {h} (g : Gauge h) (hi : i ≤ station) (ht : t ∈ (LaunchDepth.Track.screen t1) i)
    (hw : w ∈ dial.width t) (ξ) (hx : x ∈ house) : PremiumArc (arc i t w ξ x) h := by
  rcases pieces hi ht with here | he
  · exact Arcs.congr (g.arcs t here.at_j w hw ξ x hx) (same_arc here hw ξ hx)
  · let F := fun u => bar₂ (d₁ i t) (reel (f.yP ξ i) (u, x))
    have r : RegularOn F (LaunchDepth.Track.screen t1 i) :=
      (pose_reg (lifted hi ξ).reg (op_floor i) _).comp
        (.prod .id (.const _)) (fun _ hu => ⟨hu, hx⟩)
    have hm z (hz : z ∈ MovingDomain.slit) :
      t + z • w ∈ (LaunchDepth.Track.screen t1) i := shift hi ht hw hz
    have hj z (hz : z ∈ MovingDomain.slit) :
        JetBound {s | ‖s‖ ≤ lowTime} F (t + z • w) Finale.whitePrice := by
      have b := shift_bound hw hz
      have h := white_jet hi (shift hi ht hw hz)
        (mem_thicken_of_close he (b.trans_lt (short ht.1))) ξ hx
      rw [deep_near (star hi) ht.1 b] at h
      exact h
    have big : 1 < ‖zoom‖ := by rw [zoom_norm]; tfast
    have step : zoom • w ∈ {s | ‖s‖ ≤ lowTime} := by
      change ‖zoom * w‖ ≤ lowTime
      trop [zoom_norm, (dial_ok.norm_le hw).trans_lt (Theatre.span _ ht.1)]
    have op := (LaunchDepth.Track.open_screen t1 i).isOpen
    refine pale (arc_vol hi ht hw ξ hx) g.cushion (MovingDomain.fare_of_cjet r op hm hj big step) ?_
    rw [arc_zero]
    exact MovingDomain.fare_slide r op hm hj big step

lemma vortex_fare {h} (g : Gauge h) (hi : i ≤ station) (ht : t ∈ (LaunchDepth.Track.screen t1) i)
    (hw : w ∈ dial.width t) (ξ) (hx : x ∈ house) :
    Fare (fun z => vortex (f.yP ξ i) (t + z * w, x)) (PolarPhase.pr 355 / d₁ i t) := by
  have b := premium_tangent (arcs g hi ht hw ξ hx) (Finale.flat ξ x)
  refine (((LineExtensionBound.const _ (rod (d₁ i t))⁻¹).smul b).mono ?_).congr ?_
  · trop [root_cost ξ hx, norm_rod (deep_pos (star hi) t)]
  · intro z hz
    dsimp [arc, bar₂, reel]
    rw [carried hi (shift hi ht hw hz) ξ hx, plane _ _ (flat ξ x),
      inv_smul_smul₀ (rod_ne _)]

end

variable [Plate.Charges]

/-! ## Paying through the dial widths

For pairs farther apart than the physical margin, inherit kernel geometry
from the reference, as the motion shadows it even through temporal lenses.
For closer pairs use the relative-frame sector criterion.
-/

section

abbrev desk (i) := seat (PolarPhase.pr 485) duo i

omit [Quoted] [WindingPlacement.Ready₁] [Dates] [Calendar] [Repinning.Weather]
  [Plate.Room] [Plate.Clear] [RebootTheory] [Routes] [YardLaws] in
lemma reference (hi : i ≤ station) (ht : t ∈ (LaunchDepth.Track.screen t1) i) :
    Issued (desk i) (Plate.y i) t house (d₁ i t) price (rate t) width where
  ok := viewed.seat_ok (star hi)
  mem := ht
  depth := deep (star hi) t
  price := by tfast
  width_pos := by tfast
  width_le := by tfast
  cap v hv := by
    have hd := deep (star hi) t
    obtain ⟨a, b⟩ := (StressInverse.cap_le (by tfast) (by trop [hd])).mp hv
    exact ⟨a.trans (by tfast), b.trans (by trop [hd])⟩
  span := width_rate duo t
  span_small := (Theatre.span duo ht.1).le.trans (by tfast)
  sub _ h := h.1.2
  regular := (plate_reg (star hi)).mono fun _ h =>
    ⟨scr_near (star hi) ht (h.1.trans (width_rate duo t).le), h.2⟩
  hero u hu := by
    have same := hu.trans (width_rate duo t).le
    rw [← deep_near (star hi) ht.1 same]
    simpa only [rate, (Theatre.dial duo).same_reach hu] using
      plate (star hi) (scr_near (star hi) ht same)

variable [RibbonTheory] [SectorTheory]
variable {x' : AsymptoticVector3}

-- Even if the suffix estimate is paying enormous prices elsewhere,
-- positions and velocities can be charged cheaply by comparison.
omit [SectorTheory] [Quoted] [WindingPlacement.Ready₁] [Dates] [Calendar]
  [Repinning.Weather] [Plate.Room] [Plate.Clear] [RebootTheory] [Routes] [YardLaws] in
lemma pos_vel (hi : i ≤ station) (ht : t ∈ (LaunchDepth.Track.screen t1) i)
    (hw : w ∈ dial.width t) (ξ) (hx : x ∈ house) :
    Fare (fun z => f.yP ξ i (t + z * w, x)) (PolarPhase.pr 297) ∧
    Fare (fun z => MovingDomain.dot (f.yP ξ i) (t + z * w, x)) (PolarPhase.pr 297) := by
  have a := reference hi ht
  have b := (RibbonTheory.issue a le_rfl le_rfl).1
  have n := stage.near (star hi) (PolarPhase.pAngles ξ) t ht
  have d := a.ok.day ht
  have m : (t, x) ∈ ((desk i).day t).dom := a.ok.day_mem ⟨ht, hx⟩
  have h := sub_duo hw
  have cost : max ((PolarPhase.pr 400)⁻¹ / d₁ i t)
    (price ^ 64) ≤ PolarPhase.pr 297 := by trop [deep (star hi) t]
  exact ⟨((n.pos _ hx _ h).carry (b.position.time_fare d m h)).mono cost,
    ((n.vel _ hx _ h).carry (b.velocity.time_fare d m h)).mono cost⟩

abbrev pair (Y : 𝓡 × AsymptoticVector3 → AsymptoticVector3) (t w : 𝓡) (x x' : AsymptoticVector3) :=
  fun z : 𝓡 => Y (t + z * w, x) - Y (t + z * w, x')

omit [SectorTheory] [Quoted] [WindingPlacement.Ready₁] [Dates] [Calendar]
  [Repinning.Weather] [Plate.Room] [Plate.Clear] [RebootTheory] [Routes] [YardLaws] in
lemma far (hi : i ≤ station) (ht : t ∈ (LaunchDepth.Track.screen t1) i)
    (hw : w ∈ dial.width t) (ξ) (hx : x ∈ house) (hx' : x' ∈ house)
    (sep : ReferenceMotion.gap (d₁ i t) ≤ ‖pair (f.yP ξ i) t w x x' 0‖) :
    MovingDomain.Keel (pair (f.yP ξ i) t w x x') := by
  have a := reference hi ht
  have h := sub_duo hw
  have s := (RibbonTheory.issue a le_rfl le_rfl).1.slip
    (a.ok.day_mem ⟨ht, hx⟩) (a.ok.day_mem ⟨ht, hx'⟩) (w, 0) (.inl ⟨rfl, h⟩)
  have b : MovingDomain.Keel (pair (Plate.y i) t w x x') := by
    simpa [pair] using s
  have n := stage.near (star hi) (PolarPhase.pAngles ξ) t ht
  have e : Fare (fun z => pair (f.yP ξ i) t w x x' z - pair (Plate.y i) t w x x' z)
      ((PolarPhase.pr 400)⁻¹ / d₁ i t) :=
    ((n.pos _ hx _ h).sub_same (n.pos _ hx' _ h)).congr
      (fun _ _ => sub_sub_sub_comm ..)
  exact b.perturb e (by trop [e.bound MovingDomain.zero_mem_slit, sep, deep (star hi) t])

lemma keel {h} (g : Gauge h) (hi : i ≤ station) (ht : t ∈ (LaunchDepth.Track.screen t1) i)
    (hw : w ∈ dial.width t) (ξ) (hx : x ∈ house) (hx' : x' ∈ house) :
    MovingDomain.Keel (pair (f.yP ξ i) t w x x') := by
  by_cases sep : ReferenceMotion.gap (d₁ i t) ≤ ‖pair (f.yP ξ i) t w x x' 0‖
  · exact far hi ht hw ξ hx hx' sep
  let Y (p : 𝓡 × AsymptoticVector3) := f.yP ξ i (t + p.1 * w, p.2)
  have anchor : MovingDomain.freeze Y 0 = MovingDomain.freeze
    (f.yP ξ i) t := by funext y; simp [Y, MovingDomain.freeze]
  refine SectorTheory.near (Y := Y) ?_ ?_ g.lt ?_ hx hx' ?_ (not_le.mp sep)
  · exact (lifted hi ξ).reg.comp (f := fun p : 𝓡 × AsymptoticVector3 => (t + p.1 * w, p.2))
      (by fun_prop) (fun _ hp => ⟨shift hi ht hw hp.1, hp.2⟩)
  · rw [anchor]
    exact (slice hi ξ ht).hero.place.toIsChange
  · intro y hy
    obtain ⟨M, m, s⟩ := (arcs g hi ht hw ξ hy).sector
    refine ⟨M, m, s.congr ?_⟩
    intro z _
    dsimp [arc, bar₂, reel]
    rw [bar_ratio]
    rfl
  · refine (show Margin (MovingDomain.freeze Y 0 '' house)
      (ReferenceMotion.gap (d₁ i t)) from ?_) _ (mem_image_of_mem _ hx)
    rw [anchor, (slice hi ξ ht).yard_images 8 le_rfl]
    intro z hz
    exact Metric.ball_subset_closedBall.trans
      (Plate.Room.buffer (onDeck (star hi)) ht (by norm_num) z hz)

lemma through {h} (g : Gauge h) (hi : i ≤ station) (ξ) (ht : t ∈ (LaunchDepth.Track.screen t1) i)
    (hw : w ∈ dial.width t) : Width (f.yP ξ i) i t w h where
  arcs _ hx := Finale.arcs g hi ht hw ξ hx
  vortex_size _ hx := vortex_fare g hi ht hw ξ hx
  pos_vel _ hx := pos_vel hi ht hw ξ hx
  keel _ hx _ hx' := keel g hi ht hw ξ hx hx'

lemma crossing [SpanTheory] {h} (g : Gauge h) (hi : i ≤ station) (ξ) :
    Passage (f.yP ξ i) i h where
  level := stage.level (star hi) _
  slice _ ht := slice hi ξ ht
  width _ ht _ hw := through g hi ξ ht hw
  prop s hs t ht st x hx := by
    have a := span hi ξ hs ht st hx
    have b := deep (star hi) s
    have c := deep (star hi) t
    exact ⟨(SpanTheory.forward a).trans (by trop [b, c]),
      (SpanTheory.backward a).trans (by trop [b, c])⟩

end

/-! ## Through-cap variation estimates

In projecting from E+P to free P angles, we have the “aisle” ledger.
Use station or early-frame quotes to control angle variation at each
label. For spatial variation *with angle held fixed*, file even the
section-based pose on the aisle and use size bounds to recover spatial
rates there.
-/

variable [RP.Ink]

open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RP (banner Ink)

abbrev seatL (i) := seat (PolarPhase.pr 431) duo i

omit [FinalID] [Plate] [LaunchLabels.Address] [BufferedCylinder.Signal] [Repinning.Base]
  [Return.Baseline] [CoupledStages.StageGeometry] [GhostID] [Premiered] [YardLaws] [Quoted]
  [Plate.OnScreen] [WindingPlacement.Ready₁] [Dates] [Semiplay] [Calendar] [Repinning.Weather]
  [Plate.Room] [Plate.Clear] [RebootTheory] [Plate.Charges] [Routes] [JoinedLayer.Page] [Days] in
lemma projector (hi : i ≤ station) :
    VorticityClearance.Optical.Projector banner (seatL i) where
  ticket := RP.Ink.facts.rx Ink.stable
  ledger := Theatre.cubic _ (onDeck (star hi)) (by tfast) le_rfl
  sub _ hp := ⟨trivial, RP.Ink.W.symm.subset hp.2⟩
  narrow t _ _ hv := by
    have d := deep (star hi) t
    exact ((StressInverse.cap_le (by tfast) (by trop [d])).mp hv).1.trans (by tfast)

-- Use clearance's Projector: filing the pose in free angle coordinates
-- requires the spatial derivative after passing to each section.
omit [Quoted] [Plate.OnScreen] [WindingPlacement.Ready₁] [Dates]
  [Calendar] [Repinning.Weather] [Plate.Room] [Plate.Clear] [RebootTheory]
  [Plate.Charges] [YardLaws] [Routes] [JoinedLayer.Page] [Days] in
lemma aisle_file (hi : i ≤ station) (d : ℝ) :
    MovingDomain.HasLineExtensionBound (aisle duo i) (fun p => bar₂ d (taken pose (f.YP i) p)) := by
  let Y := fun σ => banner.sect σ (f.YP i)
  have a : VorticityClearance.Fresh banner (seatL i) Y := by
    unfold Y
    constructor
    · rw [VorticityClearance.roll_sect]
      exact viewed.tag (star hi)
    · rw [VorticityClearance.roll_sect, Ink.surface.da]
      exact viewed.filed (star hi)
  have u := projector hi
  have b : VorticityClearance.Fresh banner (seatL i) (fun σ => MovingDomain.dot (Y σ)) := u.deriv a _
  rw [pose, ← Semiplay.theta, aisle, ← Ink.surface.da]
  have k {Z} (h : VorticityClearance.Fresh banner (seatL i) Z) :
    VorticityClearance.Fresh banner (seatL i) (fun σ => MovingDomain.frame (Z σ)) :=
    VorticityClearance.frame_fresh u.ledger.open_dom (u.reg h) (u.deriv h)
  exact hasLineExtensionBound_pair (k a).filed (k b).filed d

omit [RP.BannerID] [Semiplay] [Calendar] [Repinning.Weather] [Plate.Room]
  [Plate.Clear] [RebootTheory] [Plate.Charges] [Ink] [Dates] in
lemma yaw_state (hi : i ≤ station) (ht : t ∈ (LaunchDepth.Track.screen t1) i)
    (hx : x ∈ house) (θ) : State (yawed i t x θ) := by
  rw [deangle]; exact current hi ht _ hx

variable {x' : AsymptoticVector3}

omit [Calendar] [Repinning.Weather] [Plate.Room]
  [Plate.Clear] [RebootTheory] [Plate.Charges] [Dates] in
lemma label (hi : i ≤ station) (ht : t ∈ (LaunchDepth.Track.screen t1) i)
    (hx : x ∈ house) (θ)
    (near : x' - x ∈ Geo.box (d₁ i t) (PolarPhase.pr 434)⁻¹) :
    Small (yawed i t x' θ - yawed i t x θ) := by
  let U (p : 𝓡 × AsymptoticVector3) := bar₂ (d₁ i t) (taken pose (f.YP i) (p.1, p.2, θ))
  let D := seatL i
  have ok := (projector hi).ledger
  have file : MovingDomain.HasLineExtensionBound D U := (aisle_file hi _).comp (Ledger.panel D _ θ)
  have jet := seat_jet ok (star hi) ht (by tfast) le_rfl le_rfl file (P := Z)
    (fun u hu d x hx => by simpa only [yawed, d] using (yaw_state hi hu hx θ).both)
  exact Small.of_small ((sway (file.reg ok.sheet) ht hx (deep_pos (star hi) t)
    (div_nonneg (reach_pos _).le (Theatre.dial _).load_pos.le)
    near (by tfast) jet (show 0 < pr 390 by tfast) (by tfast)).trans (by tfast))

variable {θ θ' : yaw}

-- The payoff of `Quote.variation`: yawing in the P angles.
omit [Encore] [Act] [GridOK] [Routes] [Depth₁] [JoinedLayer.Page] [Days] [Plate]
  [LaunchLabels.Address] [BufferedCylinder.Signal] [Repinning.Base] [Return.Baseline]
  [CoupledStages.StageGeometry] [GhostID] [Premiered] [YardLaws] [Plate.OnScreen]
  [WindingPlacement.Ready₁] [Dates] [RP.BannerID] [Semiplay] [Calendar]
  [Repinning.Weather] [Plate.Room] [Plate.Clear] [RebootTheory] [Plate.Charges] [Ink] in
lemma station_angle (ht : t ∈ (LaunchDepth.Track.screen t1) station) (hx : x ∈ house)
    (near : ‖θ' - θ‖ < bp (-2.55)) :
    Small (yawed station t x θ - yawed station t x θ') := by
  obtain ⟨L, q, e⟩ := Quoted.priced
  let V (θ) := bar₂ (d₁ station t) (L (t, x, θ))
  have a θ : Small (yawed station t x θ - V θ) := by
    have b := (e t ht 0 (zero_width _ _) x hx θ).bound MovingDomain.zero_mem_slit
    simp only [mul_zero, add_zero, Pi.sub_apply, bar₂_sub] at b
    exact Small.of_small (b.trans (by tfast))
  refine (a θ).trans (Small.trans ?_ (a θ').symm)
  have v := q.variation t ht x hx θ θ' near
  rw [bar₂_sub] at v
  exact ⟨v.1.trans (by tfast), fun i hi => (v.2 i hi).trans (by tfast)⟩

omit [Plate.OnScreen] [WindingPlacement.Ready₁] [Dates] [RP.BannerID] [Semiplay] [Calendar]
  [Repinning.Weather] [Plate.Room] [Plate.Clear] [RebootTheory] [Plate.Charges] [Ink] in
lemma angle (hi : i ≤ station) (ht : t ∈ (LaunchDepth.Track.screen t1) i) (hx : x ∈ house)
    (near : ‖θ' - θ‖ < bp (-2.55)) :
    Small (yawed i t x θ - yawed i t x θ') := by
  rw [deangle, deangle]
  rcases pieces hi ht with here | he
  · rw [same_single here _ hx, same_single here _ hx, ← deangle, ← deangle]
    exact station_angle here.at_j hx near
  · have b ξ : Small (single i t ξ x - still i t x) :=
      Small.of_small ((stage.early_pose (prior hi) ht he (PolarPhase.pAngles ξ) hx).trans (by tfast))
    exact (b _).trans (b _).symm

omit [Calendar] [Repinning.Weather] [Plate.Room]
  [Plate.Clear] [RebootTheory] [Plate.Charges] [Dates] in
lemma close (hi : i ≤ station) (ht : t ∈ (LaunchDepth.Track.screen t1) i) (hx : x ∈ house)
    (near : Within (d₁ i t) x x' θ θ') :
    Close (d₁ i t) (taken pose (f.YP i) (t, x, θ)) (taken pose (f.YP i) (t, x', θ')) :=
  state_close (yaw_state hi ht hx θ)
    ((angle hi ht hx near.2).trans (label hi ht hx _ near.1).symm)

omit [Ink] in
lemma position (hi : i ≤ station) (ht : t ∈ (LaunchDepth.Track.screen t1) i)
    (hx : x ∈ house) (hx' : x' ∈ house)
    (near : Within (d₁ i t) x x' θ θ') :
    ‖f.YP i (t, x, θ) - f.YP i (t, x', θ')‖ ≤ (PolarPhase.pr 390)⁻¹ / d₁ i t := by
  let cost := (PolarPhase.pr 390)⁻¹ / d₁ i t
  have a (x) (hx : x ∈ house) (θ) :
      ‖f.YP i (t, x, θ) - Plate.y i (t, x)‖ ≤ cost := by
    have h := ((slice hi (θ - pose x) ht).shadow x hx).1
    rw [← Show.sample_YP] at h
    simpa only [pose, NonlinearStack.sample, add_sub_cancel] using h
  have r := plate_reg (star hi)
  have s : ‖Plate.y i (t, x') - Plate.y i (t, x)‖ ≤ cost := by
    refine slide r ht hx (near.1.1.trans (by tfast)) ?_
    intro y hy
    rw [← MovingDomain.frame_mulVec
      (r.regAt ((op_floor _).mem_nhds (show (t, y) ∈ floor i from ⟨ht, hy⟩)))]
    exact (bar_mulVec_box (deep_pos (star hi) t) ((plate (star hi) ht).frame y hy).norm near.1).trans
      (by trop [deep (star hi) t])
  exact um_trans' (a x hx θ) (um_trans (a x' hx' θ') s)

variable [RibbonTheory] [SectorTheory] [SpanTheory]

lemma paid (hi : i ≤ station) : Price (f.YP i) i where
  passage := by
    obtain ⟨h, g⟩ := gauge
    refine ⟨h, g.lt, fun ξ => ?_⟩
    rw [Show.sample_YP]
    exact crossing g hi ξ
  variation _ ht _ hx _ hx' _ _ near := ⟨position hi ht hx hx' near, close hi ht hx near⟩

theorem premium : Premium :=
  ⟨fun hi => paid hi, fun hi => stage.ferrule (by tfast) (star hi)⟩

end Finale
end PressureFeedback.Geo.Fees

namespace PressureFeedback.Geo

open Analysis.AsymptoticField MovingDomain Cadence Ports PressureFeedback ReferenceMotion
open HarmonicTransfer BufferedCylinder
public theorem finale
    [RibbonTheory] [RebootTheory]
    [SectorTheory] [SpanTheory] :
    WStep (FarApart GridOK Routes Calendar Depth₁ Dates Days YardLaws
        WindingPlacement.Ready₁ Plate.OnScreen Plate.Room Plate.Charges Plate.Clear
        Repinning.Weather
        Playbill.Theatre Playbill.Semiplay Playbill.Premiered Final.Quoted RP.Ink)
      (: Final.Premium) := by
  filter_upwards
  intros
  exact Fees.Finale.premium

end PressureFeedback.Geo

end

end OAI.MathematicalPhysics.NavierStokes
