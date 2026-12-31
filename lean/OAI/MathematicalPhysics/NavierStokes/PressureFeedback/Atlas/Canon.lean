module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.Reading
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Concierge.Arrival
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Edition
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths.Rules
public import OAI.Analysis.AsymptoticField.MovingDomain.CompositionBounds


open OAI.Analysis.AsymptoticField PlanarIsometry
open SeparatedParameters OAI.Analysis.PotentialTheory.BiotSavart
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Atlas

open Cadence Analysis.AsymptoticField MovingDomain PressureFeedback PortEnvironment Set Ports
open VorticityClearance SupplementaryPaths
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Concierge
  (incumbent_passage incumbent_variation)
open scoped FastCol Matrix Matrix.Norms.Elementwise FastMatrix

set_option autoImplicit false
variable [Scale]

section WakeEstimate

open Filter Topology

variable [NearlyInternal.ColKernelTheory]

/-- Reading the gradient: replacing actual by incident costs at most the vorticity. -/
lemma ambient_cost {Ω K} {Y v H} {x : AsymptoticVector3}
    (vLaw : MovingDomain.Velocity Ω K Y v (H ∘ Y)) (hx : x ∈ Ω)
    (r : RegularAt H (Y x)) {A} (curl : ∀ y ∈ Ω, ‖MovingDomain.curlAt Y v y‖ ≤ A) :
    ‖MovingDomain.jacAt Y v x - jacobianWithin univ H (Y x)‖ ≤ A := by
  have e : v =ᶠ[𝓝 x] (H + MovingDomain.glowAt Ω Y v) ∘ Y :=
    mem_of_superset (vLaw.place.nhds hx) (fun _ => vLaw.velo _)
  have g := vLaw.regular_glow.regAt (x := Y x) univ_mem
  rw [MovingDomain.jacAt_congr .rfl e, vLaw.place.jacAt_comp (v := _ + _) hx (r.add g),
    jacobianWithin_add r.diff g.diff, add_sub_cancel_left]
  exact NearlyInternal.jacobianWithin_cBs_le vLaw.regular_put vLaw.supp_put
    (MovingDomain.put_norm_le ((norm_nonneg _).trans (curl x hx)) curl) _

end WakeEstimate

/-! ## Two column helpers -/

lemma fare_cols {f : 𝓡 → AsymptoticMatrix3} {a : ℝ}
    (h : ∀ j, Fare (fun z => f z *ᵥ asymptoticUnitVec j) a) :
    Fare f a :=
  LineExtensionBound.of_entry (h 0).nonneg fun i j => ((h j).apply i).congr fun _ _ => by
    dsimp only; rw [asymptoticUnitVec, Matrix.mulVec_single_one]; rfl

lemma fare_horizontal {f : 𝓡 → AsymptoticMatrix3} {a : ℝ}
    (h : ∀ j, j ≠ 2 → Fare (fun z => f z *ᵥ asymptoticUnitVec j) a) :
    Fare (fun z => f z * H) a := by
  refine fare_cols fun j => ?_
  simp only [← Matrix.mulVec_mulVec]
  by_cases e : j = 2
  · subst j
    simp only [diag_v, zero_smul, Matrix.mulVec_zero]
    exact (LineExtensionBound.zero _).mono (h 0 (by decide)).nonneg
  · simp only [diag_h _ _ e, one_smul]; exact h _ e

variable [Params]

section
open Repinning

/-!
## Clearance weather

Through deep hours, pinned weather. This gives a cheap price for
the temporal reboot. It is also exactly the same incident as in
the old motion on the early overlap with T₁ — before the pin
opens.
-/

variable {t : 𝓡}

wvariable GridOK Calendar

wvariable Routes in
lemma prefix_one (ht : t ∈ prefixDays) : t < 1 :=
  (prefix_small ht).trans (by norm_num)

wvariable HarmonicTransfer.FarApart HarmonicTransfer.BufferedCylinder.Dates Repinning.Weather

wvariable Routes in
lemma prefix_hold {x} (pin : Pin Launch.Strip.dial x) {i} (hi : i ≤ t2.m)
    (ht : t ∈ prefixDays) (h : t ∈ (LaunchDepth.Track.path t2) i) :
    x.ambient t = Pack.ambient 0 t :=
  Weather.held pin ⟨prefix_pin hi h ht, prefix_one ht⟩

wvariable Bonded

lemma play : EarlyPlay t2 t2.m Cleared.x :=
  Weather.two.earlyPlay Bonded.bill.pin le_rfl
    fun _ h => prefix_pin (Nat.zero_le _) h.1 (onset_prefix h.2)

lemma fair (r : Ride) :
    Fair Launch.Strip.dial (patch (LaunchDepth.Track.path t2 r.i)) r.atm (big 300) :=
  Weather.two.fair Launch.Strip.dial_ok Bonded.cheap le_rfl play r.bounded

wvariable Routes

lemma mild (r : Ride) :
    Temperate (patch (LaunchDepth.Track.path t2 r.i ∩ prefixDays)) (fun _ => clear⁻¹) 1 r.atm clear :=
  Weather.two.early (LaunchDepth.Track.open_toGate t1 _).isOpen
    (Routes.routes₁.to_mono GridOK.star.lt.le le_rfl)
    (fun _ h => prefix_hold Bonded.bill.pin (Nat.zero_le _) h.2 h.1) r.bounded

wvariable Clearances

lemma overlap (r : Ride) {x} (pin : Pin Launch.Strip.dial x)
    (ht : t ∈ J) (py : t ∈ prefixDays) :
    r.atm t = x.ambient t := by
  have h := (J_screen r.bounded ht).2
  exact (Clearances.spans.back r.bounded ht).trans
    ((prefix_hold Bonded.bill.pin r.bounded py h).trans (prefix_hold pin r.bounded py h).symm)

end

wvariable HarmonicTransfer.BufferedCylinder.Day HarmonicTransfer.BufferedCylinder.Hall
variable {t : 𝓡} {x y : AsymptoticVector3}

/-!
## Frame prices from the previous motion
-/

section

wvariable Playbill.FinalID CoupledStages.StageGeometry

/-- The actual previous placement, not just a leading approximation. -/
def prev := incumbent.Y

/-- Incumbent Cauchy invariant. -/
def imprint (σ : Angle) := WaveMatch.spin (incumbent.mint σ)

open Geo

wvariable Accepted in
lemma prev_move (σ) : MovingDomain.Move rearLot (prev σ) := (Accepted.owner.run σ).euler.move

wvariable Accepted in
lemma imprint_eq (σ) (ht : t ∈ J) (hx : x ∈ room) :
    imprint σ x = Geo.spin (Geo.reel (prev σ) (t, x)) := by
  have hz : (t, x) ∈ rearLot := ⟨ht, hx⟩
  have vol := (prev_move σ).vol _ hz
  have e : vortex (prev σ) (t, x) = MovingDomain.frame (prev σ) (t, x) *ᵥ imprint σ x :=
    (Accepted.owner.run σ).cauchy ord_J _ hz
  exact (Fees.spin_eq vol e).symm

wvariable Final.Premium

lemma prev_slice (σ) (ht : t ∈ J) : Final.Slice (prev σ) 0 t := by
  obtain ⟨_, _, h⟩ := Concierge.incumbent_passage
  exact (h σ).slice _ ht

lemma prev_frame (σ) (ht : t ∈ J) (hx : x ∈ room) :
    ‖bar (depthProfile t) (MovingDomain.frame (prev σ) (t, x))‖ ≤ big 361 :=
  ((prev_slice σ ht).hero.frame x hx).norm

wvariable GridOK Calendar Routes Accepted in
lemma imprint_size (σ) (hx : x ∈ room) :
    ‖imprint σ x‖ ≤ big 354.4 := by
  rw [imprint_eq σ launch_J hx]
  exact (prev_slice σ launch_J).spin_size _ hx

wvariable Depth₁

/-- Horizontal prices on a sharp time arc. Read directly from EP for better prices (cf. the `adj`
and `adjVel` proofs in Concierge/Arrival). -/
lemma prev_arc (σ) (ht : t ∈ J) (hx : x ∈ room)
    {w} (hw : w ∈ strip_width t) :
    1 ≤ ‖Geo.wedge (MovingDomain.frame (prev σ) (t, x))‖ * depthProfile t ^ 2 * big 350 ∧
    ∀ j, j ≠ 2 →
      Fare (fun z => col₂ j (Geo.reel (prev σ) (t + z * w, x))) (big 350 / depthProfile t) := by
  obtain ⟨_, _, h⟩ := Concierge.incumbent_passage
  have a := ((h σ).width _ ht _ hw).arcs _ hx
  refine ⟨?_, ?_⟩
  · have w : (big 350)⁻¹ ≤ ‖wedge (bar (depthProfile t) (MovingDomain.frame (prev σ) (t, x)))‖ := by
      simpa only [zero_mul, add_zero, bar₂, Geo.reel, prev] using a.transverse
    rw [Fees.wedge_bar (depthProfile_pos t)] at w
    change _ ≤ ‖wedge _‖ * _ * _
    trop [w, depthProfile_pos t]
  intro j hj
  apply (((LineExtensionBound.const _ (rod (depthProfile t))⁻¹).smul
    (a.horiz j hj)).mono ?_).congr
  · intro z _
    simp only [col₂, bar₂, Fees.plane_col _ _ hj]
    ext1 <;> exact (inv_smul_smul₀ (rod_ne _) _).symm
  · rw [norm_inv, norm_rod (depthProfile_pos t)]
    trop [depthProfile_pos t]

wvariable Accepted in
lemma prev_low (σ) (ht : t ∈ J) (hx : x ∈ room) (h : big 490 ≤ depthProfile t) :
    Face (depthProfile t) Final.lowPrice (Geo.reel (prev σ) (t, x)) := by
  have b : ‖bar₂ (depthProfile t) (Geo.reel (prev σ) (t, x))‖ ≤ Final.lowPrice :=
    ((prev_slice σ ht).low h).2 _ hx
  exact face_of_bar (depthProfile_pos t) ((prev_move σ).vol (t, x) ⟨ht, hx⟩)
    ((norm_fst_le _).trans b) ((norm_snd_le _).trans b)

wvariable HarmonicTransfer.FarApart GridOK
variable {σ τ : Angle}

wvariable Calendar Routes HarmonicTransfer.BufferedCylinder.Dates Accepted in
lemma prev_leaf (σ) (ht : t ∈ J) (hx : x ∈ room) :
    Leaf (prev σ) (imprint σ x) (t, x) := by
  have hz : (t, x) ∈ rearLot := ⟨ht, hx⟩
  have hr := Accepted.owner.run σ
  refine ⟨(prev_move σ).regAt hz,
    (prev_move σ).vol _ hz, hr.euler.div _ hz, hr.cauchy ord_J _ hz, ?_,
    (imprint_size σ hx).trans (by tfast), ?_⟩
  · rw [imprint_eq σ ht hx]
    obtain ⟨_, _, h⟩ := Concierge.incumbent_passage
    exact ((h σ).level _ ht _ hx).1
  have zero := breadth_strip (show ‖(0 : 𝓡)‖ ≤ breadth t by simpa using (breadth_pos t).le)
  obtain ⟨w, a⟩ := prev_arc σ ht hx zero
  refine ⟨⟨norm_columns_H.mpr fun j hj => ?_, norm_columns_H.mpr fun j hj => ?_⟩, w⟩
  · simpa only [zero_mul, add_zero, col₂] using (a j hj).fst.bound MovingDomain.zero_mem_slit
  · simpa only [zero_mul, add_zero, col₂] using (a j hj).snd.bound MovingDomain.zero_mem_slit

wvariable Playbill.Premiered Playbill.Semiplay in
lemma prev_step
    (ht : t ∈ J) (hx : x ∈ room) (hy : y ∈ room)
    (move : y - x ∈ step (vega ^ 4))
    (turn : turned ((RP.banner.theta y + τ) - (RP.banner.theta x + σ))) :
    Blade (depthProfile t) turnFee (Geo.reel (prev τ) (t, y) - Geo.reel (prev σ) (t, x)) := by
  have m : y - x ∈ step (waxX * depthProfile t ^ 3) := ⟨move.1, by
    trop [move.2, d₁_max t, depthProfile_pos t, vega_lo]⟩
  have b : ‖bar₂ (depthProfile t) (Geo.reel (prev τ) (t, y) - Geo.reel (prev σ) (t, x))‖ ≤ turnFee :=
    (Concierge.incumbent_variation ht hx hy m turn).2.all.trans (by tfast)
  exact blade_of_bar (depthProfile_pos t)
    ((norm_fst_le _).trans b) ((norm_snd_le _).trans b)

end

/-!
## Short shifts in the previous motion
-/

section
variable {e : ℝ}

open Geo

/-- Last gate of T₁. Here depth is 1. -/
abbrev dusk := t1.gate t1.m

wvariable GridOK Calendar in
lemma dusk_J : dusk ∈ J := gate_J le_rfl

wvariable GridOK Calendar Routes Depth₁ Depth₂ in
lemma dusk_depth : depthProfile dusk = 1 := calc
  _ = depth nodeV dusk := (depth_J nodeV_le dusk_J).symm
  _ = _ := (depth_gate nodeV_le le_rfl).trans Depth₁.endR

wvariable HarmonicTransfer.FarApart YardLaws in
lemma rear_segment {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
    {f : Point → E} (r : RegularOn f rearLot) (ht : t ∈ J) (hx : x ∈ room)
    (sm : ‖y - x‖ ≤ (big 290)⁻¹)
    {a : ℝ}
    (cost : ∀ z ∈ room, ‖z - x‖ ≤ ‖y - x‖ → ‖dirDerivWithin univ (0, y - x) f (t, z)‖ ≤ a) :
    ‖f (t, y) - f (t, x)‖ ≤ a := by
  rw [show (t, y) = (t, x) + (0, y - x) by simp]
  refine segment r rear_open.isOpen fun s hs => ?_
  rw [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]
  have close : ‖x + s • (y - x) - x‖ ≤ ‖y - x‖ := by rw [add_sub_cancel_left]; trop [hs]
  have hz := YardLaws.stable hx ((close.trans sm).trans (by tfast))
  exact ⟨⟨ht, hz⟩, cost _ hz close⟩

/-- Depth-normalized prices at small shifts. -/
structure Hop (t : 𝓡) (x y : AsymptoticVector3) (e : ℝ) : Prop where
  pos : 0 < e
  small : e ≤ (big 290)⁻¹
  shift : y - x ∈ box (depthProfile t) e

wvariable Depth₁

lemma hop_flat (pos : 0 < e) (sm : e ≤ (big 290)⁻¹)
    (n : ‖y - x‖ ≤ e) (z : y 2 = x 2) : Hop t x y e :=
  ⟨pos, sm, n, by rw [Pi.sub_apply, z, sub_self, norm_zero]; trop [pos, depthProfile_pos t]⟩

namespace Hop
variable (h : Hop t x y e)
include h

wvariable HarmonicTransfer.FarApart YardLaws Final.Premium Accepted

lemma position (σ) (ht : t ∈ J) (hx : x ∈ room) :
    ‖prev σ (t, y) - prev σ (t, x)‖ ≤ big 361 * (e / depthProfile t) := by
  refine rear_segment (prev_move σ).reg ht hx (h.shift.1.trans h.small) fun z hz _ => ?_
  rw [← MovingDomain.frame_mulVec ((prev_move σ).regAt (p := (t, z)) ⟨ht, hz⟩)]
  exact bar_mulVec_box (depthProfile_pos t) (prev_frame σ ht hz) h.shift

lemma pose (σ) (ht : t ∈ J) (hx : x ∈ room) :
    ‖bar₂ (depthProfile t) (Geo.reel (prev σ) (t, y) - Geo.reel (prev σ) (t, x))‖ ≤ big 491 * e := by
  have r := (prev_move σ).reg
  have reg : RegularOn (fun q => bar₂ (depthProfile t) (Geo.reel (prev σ) q)) rearLot :=
    (reg_fb r rear_open.isOpen _).prod (reg_fb (r.timeDot rear_open.isOpen) rear_open.isOpen _)
  rw [Fees.bar₂_sub]
  refine rear_segment reg ht hx (h.shift.1.trans h.small) fun z hz _ => ?_
  let c := rod (Final.space / e)
  have nc : ‖c‖ = Final.space / e := norm_rod (by trop [h.pos])
  have v : c • ((0, y - x) : Point) ∈ cone (depthProfile t) (Final.time t) Final.space := by
    rw [Prod.smul_mk, smul_zero]
    exact ⟨norm_zero.trans_le (by trop [reach_pos t]),
      box_mono (depthProfile_pos t) (by trop [nc, h.pos]) (smul_box _ h.shift)⟩
  apply ((((prev_slice σ ht).frame _ hz).dirDerivWithin_of_smul_mem (rod_ne _) v).norm).trans
  trop [nc, h.pos]

lemma read (σ) (ht : t ∈ J) (hx : x ∈ room) :
    Hem (depthProfile t) (big 491 * e) (Geo.reel (prev σ) (t, x)) (Geo.reel (prev σ) (t, y)) ∧
    ‖edge (MovingDomain.frame (prev σ) (t, y)) - edge
      (MovingDomain.frame (prev σ) (t, x))‖ ≤ big 491 * e * depthProfile t ^ 2 := by
  have p := h.pose σ ht hx
  have u := (norm_fst_le _).trans p
  refine ⟨heads_of_bar (depthProfile_pos t) u ((norm_snd_le _).trans p), ?_⟩
  unfold edge
  rw [← Matrix.sub_mulVec, ← norm_column_V]
  change ‖bar _ (MovingDomain.frame _ _ - MovingDomain.frame _ _)‖ ≤ _ at u
  rw [norm_bar (depthProfile_pos t)] at u
  trop [depthProfile_pos t, u, h.pos]

wvariable GridOK Calendar Routes Depth₂

/-- To price the invariant change go to dusk, where any such move is cheap. -/
lemma stamp_cost (σ) (hx : x ∈ room) (hy : y ∈ room) :
    ‖imprint σ y - imprint σ x‖ ≤ big 492 * e := by
  have k : Hop dusk x y e := ⟨h.pos, h.small, h.shift.1, by
    rw [dusk_depth, one_pow, div_one]; exact (norm_le_pi_norm _ _).trans h.shift.1⟩
  have m := k.pose σ dusk_J hx
  rw [dusk_depth, Fees.bar₂_one] at m
  have fee z (hz : z ∈ room) : ‖Geo.reel (prev σ) (dusk, z)‖ ≤ big 361 := by
    rw [← Fees.bar₂_one (Geo.reel _ _), ← dusk_depth]
    exact ((prev_slice σ dusk_J).frame _ hz).norm
  rw [imprint_eq σ dusk_J hx, imprint_eq σ dusk_J hy]
  exact (Fees.spin_sub ..).trans (by trop [fee _ hx, fee _ hy, m, h.pos])

end Hop

end

/-!
## Motion costs of the wake
-/

section

variable {s w : 𝓡}

wvariable HarmonicTransfer.FarApart GridOK Calendar HarmonicTransfer.BufferedCylinder.Dates Depth₁ in
lemma day_depth (ht : t ∈ J) (h : RP.D.clock.same t s) : depthProfile s = depthProfile t :=
  Depth₁.line.nearby (Nat.zero_le _)
    ((h.trans_lt (Launch.Strip.dial_brief ht.1)).trans (by tfast))

wvariable HarmonicTransfer.Material.Farm

private abbrev stock := print slim

/-- The vertical spatial width here. -/
abbrev smoke := slim⁻¹

wvariable HarmonicTransfer.FarApart GridOK Calendar HarmonicTransfer.BufferedCylinder.Dates in
private lemma grid_dirs (t) : grid t fineX smoke ⊆ stock.dirs t := by
  intro v hv
  refine ⟨Launch.Strip.dial_ok.norm_le (breadth_strip hv.1),
    (StressInverse.cap_le (by tfast) (by tfast)).mpr ⟨?_, hv.2.2⟩⟩
  rw [norm_asymptoticVector3]; trop [hv.2.1, hv.2.2]

wvariable Warped

private lemma stock_ok : stock.OK := Warped.paper

private lemma canon_stock (σ) : MovingDomain.HasLineExtensionBound stock
    (canon σ) := (Warped.bill σ).filed

private lemma prev_stock (σ) : MovingDomain.HasLineExtensionBound stock (prev σ) := Warped.pages σ

lemma canon_position (σ) (ht : t ∈ J) (hx : x ∈ room) :
    ‖canon σ (t, x) - prev σ (t, x)‖ ≤ Wake.fee / depthProfile t := by
  simpa only [Pi.sub_apply] using!
    (Warped.bill σ).change.bound stock_ok.clock ht hx

lemma canon_speed (σ) (ht : t ∈ J) (hx : x ∈ room) :
    ‖MovingDomain.dot (canon σ) (t, x) - MovingDomain.dot (prev σ)
      (t, x)‖ ≤ Wake.fee / depthProfile t := by
  simpa only [Pi.sub_apply] using!
    (Warped.bill σ).velocity.bound stock_ok.clock ht hx

wvariable HarmonicTransfer.FarApart GridOK Calendar
  HarmonicTransfer.BufferedCylinder.Dates Depth₁ Accepted Bonded in
/-- CJets of position and velocity including time directions. -/
lemma canon_written (σ) (ht : t ∈ J) (hx : x ∈ room) :
    Written (canon σ) (t, x) fineX smoke := by
  have hp := stock_ok.day_mem (p := (t, x)) ⟨ht, hx⟩
  refine ⟨(((canon_stock σ).day t).cjet_day stock_ok ht
    (fun p h => Bonded.cage _ p h.1) hp).mono_set (grid_dirs t), ?_⟩
  have dv : MovingDomain.HasLineExtensionBound stock
    (MovingDomain.dot (canon σ)) := (canon_stock σ).cd stock_ok.sheet _
  refine ((dv.day t).cjet_day stock_ok ht ?_ hp).mono_set (grid_dirs t)
  rintro ⟨s, y⟩ ⟨⟨hs, hy⟩, _⟩
  have prev_vel : ‖MovingDomain.dot (prev σ) (s, y)‖ ≤ big 351 :=
    (Accepted.legacy.each σ).vel.bound stock_ok.clock hs hy
  trop [prev_vel, canon_speed σ hs hy, depthProfile_floor s]

/-! ### Reading column prices -/

private lemma stock_col {f : Pose} {a} (ht : t ∈ J)
    (hf : MovingDomain.LineExtensionBound (stock.day t) f a) (j) :
    MovingDomain.LineExtensionBound (stock.day t) (fun p => MovingDomain.frame
      f p *ᵥ asymptoticUnitVec j) (a * ‖stock.cap t (asymptoticUnitVec j)‖) :=
  (hf.dirDerivWithin_space_day stock_ok ht _).congr fun _ hp =>
    MovingDomain.frame_mulVec ((hf.reg (stock_ok.day ht).sheet).regAt
      ((stock_ok.day ht).open_dom.mem_nhds hp)) _

wvariable HarmonicTransfer.FarApart

private lemma stock_frame {f : Pose} (ht : t ∈ J) (hx : x ∈ room) (hw : w ∈ strip_width t)
    (hf : MovingDomain.HasLineExtensionBound stock f) :
    MovingDomain.HasLineExtensionBound MovingDomain.solo
      (fun z => MovingDomain.frame f (t + z * w, x)) := by
  obtain ⟨a, hf⟩ := hf.day t
  refine ⟨a * slim, fare_cols fun j => ?_⟩
  apply ((stock_col ht hf j).time_fare (stock_ok.day ht)
    (stock_ok.day_mem (p := (t, x)) ⟨ht, hx⟩) hw).mono
  exact mul_le_mul_of_nonneg_left
    ((StressInverse.cap_upper
      (by tfast) (by tfast) _).trans (by rw [norm_asymptoticUnitVec, mul_one]))
    hf.nonneg

abbrev canon_fee := boost (-0.0089)

wvariable GridOK Calendar HarmonicTransfer.BufferedCylinder.Dates Depth₁

/-- Horizontal columns priced on differences. First the day-wide loan
at given depth, then the derivative at the horizontal rate. -/
private lemma stock_slip {f g : Pose}
    (hf : MovingDomain.HasLineExtensionBound stock f)
      (hg : MovingDomain.HasLineExtensionBound stock g)
    (u : Hourly (f - g) (fun t => Wake.fee / depthProfile t))
    (ht : t ∈ J) (hx : x ∈ room) (hw : w ∈ strip_width t) :
    Fare (fun z => (MovingDomain.frame f (t + z * w, x) - MovingDomain.frame g (t + z * w, x)) * H)
      (canon_fee / depthProfile t) := by
  have filed : MovingDomain.HasLineExtensionBound stock (f - g) := (hf.loan.sub hg.loan).filed
  have A : MovingDomain.LineExtensionBound (stock.day t) (f - g) (Wake.fee / depthProfile t) :=
    (filed.day t).improve (stock_ok.day ht) (by trop [depthProfile_pos t]) fun p hp => by
      rw [← day_depth ht hp.2]
      exact u _ hp.1.1 _ hp.1.2
  refine fare_horizontal fun j hj => ?_
  have B : MovingDomain.LineExtensionBound (stock.day t)
    (fun p => (MovingDomain.frame f p - MovingDomain.frame g p) *ᵥ asymptoticUnitVec j)
      (canon_fee / depthProfile t) := by
    refine ((stock_col ht A j).mono ?_).congr fun p hp => ?_
    · change _ * ‖StressInverse.cap waxX slim _‖ ≤ _
      rw [StressInverse.cap_norm (by tfast) (by tfast), norm_asymptoticUnitVec,
        show asymptoticUnitVec j 2 = 0 from Pi.single_eq_of_ne hj.symm _]
      trop [depthProfile_pos t]
    · have h := stock_ok.open_dom.mem_nhds hp.1
      exact congrArg (· *ᵥ asymptoticUnitVec j) (MovingDomain.frame_sub
        ((hf.reg stock_ok.sheet).regAt h) ((hg.reg stock_ok.sheet).regAt h)).symm
  exact B.time_fare (p := (t, x)) (w := w) (stock_ok.day ht) (stock_ok.day_mem ⟨ht, hx⟩) hw

/-- Apply to the dotted frame. -/
private lemma canon_arc_slip (σ) (ht : t ∈ J) (hx : x ∈ room) (hw : w ∈ strip_width t) :
    Fare (fun z => (MovingDomain.frame (MovingDomain.dot (canon σ)) (t + z * w, x) -
      MovingDomain.frame (MovingDomain.dot (prev σ)) (t + z * w, x)) * H)
        (canon_fee / depthProfile t) :=
  stock_slip ((canon_stock σ).cd stock_ok.sheet _) ((prev_stock σ).cd stock_ok.sheet _)
    (Warped.bill σ).velocity ht hx hw

/-- At each point the horizontal difference is cheap. -/
lemma canon_hem (σ) (ht : t ∈ J) (hx : x ∈ room) :
    Hem (depthProfile t) canon_fee (Geo.reel (prev σ) (t, x)) (Geo.reel (canon σ) (t, x)) := by
  have zero := stock_ok.clock.zero ht
  constructor
  · have h := stock_slip (canon_stock σ) (prev_stock σ) (Warped.bill σ).change ht hx zero
    simpa only [zero_mul, add_zero] using! h.bound MovingDomain.zero_mem_slit
  · simpa only [zero_mul, add_zero] using! (canon_arc_slip σ ht hx zero).bound
      MovingDomain.zero_mem_slit

wvariable Geo.Final.Premium in
/-- Including a temporal price for the dotted horizontal columns —
for the quiet lane reader in `Rail`. -/
lemma canon_cover (σ) (ht : t ∈ J) (hx : x ∈ room) (hw : w ∈ strip_width t) :
    Cover (depthProfile t) bladePrice (LeadingFrame.ray (path (canon σ) x) t w) := by
  have f : Fare (fun z => MovingDomain.frame (MovingDomain.dot (prev σ)) (t + z * w, x) * H)
    (big 350 / depthProfile t) :=
    fare_horizontal fun j hj => ((prev_arc σ ht hx hw).2 j hj).snd
  refine ⟨stock_frame ht hx hw (canon_stock σ), stock_frame ht hx hw
    ((canon_stock σ).cd stock_ok.sheet _), ?_⟩
  change Fare (fun z => MovingDomain.frame (MovingDomain.dot (canon σ)) (t + z * w, x) * H) _
  exact (((canon_arc_slip σ ht hx hw).add f).mono (by trop [depthProfile_pos t])).congr
    fun z _ => by simp only [sub_mul, sub_add_cancel]

end

/-!
## Wind comparison through the overlap
-/

open Geo Repinning Metric

private abbrev ball : Set AsymptoticVector3 := closedBall 0 1

wvariable Bonded in
lemma canon_move (σ) : MovingDomain.Move rearLot (canon σ) := (Bonded.tail σ).move

wvariable Warped in
lemma brand_cost (σ x) :
    ‖brand σ x - rhythm x • imprint σ x‖ ≤ Wake.fee :=
  Warped.spin σ x

wvariable HarmonicTransfer.FarApart Depth₁
  HarmonicTransfer.Material.Farm NearlyInternal.ColKernelTheory in
private lemma drift {Y : Pose} {K} {b : AsymptoticVector3 → AsymptoticVector3}
    {H : HarmonicTransfer.TwoRegionControl.Wind} (ht : t ∈ J) (hx : x ∈ room)
    (vLaw : MovingDomain.Euler rearLot K Y (recv H Y) 0)
    (leaf : ∀ y ∈ room, Leaf Y (b y) (t, y)) (r : RegularAt (H t) (Y (t, x))) :
    ‖strain Y (t, x) - jacobianWithin univ (H t) (Y (t, x))‖ ≤ big 355 / depthProfile t :=
  ambient_cost (H := H t) (vLaw.velocity t) ⟨ht, hx⟩ r fun _ hy => (leaf _ hy.2).curl_price

wvariable HarmonicTransfer.FarApart GridOK Calendar Routes Accepted

wvariable HarmonicTransfer.BufferedCylinder.Dates Bonded Clearances Repinning.Weather in
private lemma zephyr (ht : t ∈ J) (py : t ∈ prefixDays) :
    Cleared.x.ambient t = incumbent.x.ambient t ∧
    RegularOn (Cleared.x.ambient t) ball ∧
    ∀ x ∈ ball, JetBound ball (jacobianWithin univ (Cleared.x.ambient t)) x clear := by
  let r := Ride.park 0
  rw [← show r.atm t = Cleared.x.ambient t from Clearances.spans.back r.bounded ht]
  have maps : MapsTo (Prod.mk t) ball (patch (LaunchDepth.Track.path t2 r.i ∩ prefixDays)) :=
    fun _ h => ⟨⟨ht.1, mem_closedBall_zero_iff.mp h, fun k => ((prefix_one py).not_ge k).elim⟩,
      (J_screen r.bounded ht).2, py⟩
  refine ⟨overlap r Accepted.owner.resident.balanced.pin ht py,
    (mild r).reg.comp (by fun_prop) maps, fun x hx => ?_⟩
  have h : PositiveOrderJetBound ball (Prod.mk t) x
      ({z | ‖z‖ ≤ clear⁻¹} ×ˢ {y | ‖y‖ ≤ 1}) :=
    (PositiveOrderJetBound.const t (norm_zero.trans_le (by tfast))).prod
      (.id (by simp) (fun _ h => mem_closedBall_zero_iff.mp h))
  exact (((mild r).jet _ (maps hx)).comp h).jacobianWithin_of_asymptoticUnitVec_mem
    fun _ => mem_closedBall_zero_iff.mpr (norm_asymptoticUnitVec _).le

wvariable Final.Premium Warped

lemma brand_size (σ) (hx : x ∈ room) : ‖brand σ x‖ ≤ big 354.9 := by
  trop [brand_cost σ x, norm_rhythm x, imprint_size σ hx]

wvariable HarmonicTransfer.BufferedCylinder.Dates Depth₁ YardLaws Bonded Manifest

/-- Cauchy, conditioning, horizontal estimates on the canonical motion. -/
lemma canon_leaf (σ) (ht : t ∈ J) (hx : x ∈ room) :
    Leaf (canon σ) (brand σ x) (t, x) := by
  have hz : (t, x) ∈ rearLot := ⟨ht, hx⟩
  refine ⟨(canon_move σ).regAt hz,
    (canon_move σ).vol _ hz, (Bonded.tail σ).div _ hz,
    ?_, spin_up _ x, brand_size σ hx,
    (prev_leaf σ ht hx).loom.sew (depthProfile_pos t) (by tfast) (canon_hem σ ht hx) (by tfast)⟩
  have k := (Ride.park_eq σ hz).symm
  change MovingDomain.curlY _ (MovingDomain.dot (canon σ)) (t, x) = _
  rw [MovingDomain.curlY_congr k
    (k.eventuallyEq_nhds.mono fun _ => MovingDomain.dot_congr), MovingDomain.frame_congr k]
  exact Manifest.cauchy _ _ (Ride.park_in σ hz)

wvariable Depth₂ Clearances Repinning.Weather
variable [NearlyInternal.ColKernelTheory]

/-- Same-label gradient difference: in deep hours use the pin,
Euler and vorticity control. Needed in the vertical column comparison. -/
lemma strain_close (σ) (ht : t ∈ J) (hx : x ∈ room) :
    ‖strain (canon σ) (t, x) - strain (prev σ) (t, x)‖ ≤ big 495 / depthProfile t := by
  rcases le_total (depthProfile t) (big 490) with low | deep
  · trop [low, depthProfile_pos t, (prev_leaf σ ht hx).strain_size, (canon_leaf σ ht hx).strain_size]
  rw [show depthProfile t = depth nodeV t from (depth_J nodeV_le ht).symm] at deep
  -- So the incident fields agree.
  obtain ⟨eq, hr, j⟩ := zephyr ht (to_prefix nodeV_le ht.1 deep)
  let a := prev σ (t, x)
  let b := canon σ (t, x)
  have ha : ‖a‖ ≤ 1 := (Accepted.owner.run σ).size _ ⟨ht, hx⟩
  have hb : ‖b‖ ≤ 1 := Bonded.cage σ _ ⟨ht, hx⟩
  have op : IsOpen ball := IsUltrametricDist.isOpen_closedBall _ one_ne_zero
  have n := drift ht hx (Bonded.tail σ) (fun _ => canon_leaf σ ht)
    (hr.regAt (op.mem_nhds (mem_closedBall_zero_iff.mpr hb)))
  have o := drift (Y := prev σ) ht hx (Accepted.owner.run σ).euler (fun _ => prev_leaf σ ht)
    (eq ▸ hr.regAt (op.mem_nhds (mem_closedBall_zero_iff.mpr ha)))
  rw [← eq] at o
  -- This leaves just spatial displacement on their common field.
  have seg (s : 𝓡) (hs : s ∈ Icc (0 : 𝓡) 1) : a + s • (b - a) ∈ ball :=
    mem_closedBall_zero_iff.mpr (by trop [ha, hb, norm_mono hs.1 hs.2])
  have diff := (hr.jacobianWithin_univ op).lip_of_cjet op seg zero_lt_one j
  let B := jacobianWithin univ (Cleared.x.ambient t)
  rw [norm_sub_rev] at o
  rw [← sub_add_sub_cancel _ (B b), ← sub_add_sub_cancel (B b) (B a)]
  trop [depthProfile_pos t, n, o, diff, canon_position σ ht hx]

end PressureFeedback.Atlas

end

end OAI.MathematicalPhysics.NavierStokes
