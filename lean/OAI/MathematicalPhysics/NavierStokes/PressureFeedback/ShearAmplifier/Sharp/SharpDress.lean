module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Sharp.AligningKHSlotsToTraces
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Warp.Width
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Charged
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Tread
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Sharp.Closing
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Rehearsal.Aisle
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Layout
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Warp.WarpStep
import OAI.Analysis.AsymptoticField.MatrixNorm
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RankOneShear.AlgebraForRankOneShears

/-!
# Port through-chamber frame

On the flight at the chosen dial (in phases). Rehearsal gives
alignment through all of each port; the trace licenses and costs
apply to these actual amplitudes, including tapers.

* Last-slot angular invariances and mean.
* Reading back the chosen flight on ports against the trace.
* KH Leader test (whole chamber).
* Input to the static shift.
* Hence the Elegant curtain and chamber tests.
-/

open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.ShearAmplifier.Sharp

open Analysis.AsymptoticField Set PortEnvironment MovingDomain Cadence NonlinearStack FinalInsertion
open scoped FastCol Matrix Matrix.Norms.Elementwise

open Leader.Forecast (movie)

/-!
## Independence of probe angle; zero last-angle mean of final slip

By agreement we have a path on the room. The path carries
the last-angle averaging identity directly in the slot
symbols: the dark gate allows collapsing the slot mean to just
the one angle.
-/

namespace Rotation
open SymbolAlgebra
variable [Scale]

section
wvariable Room Writer Radio Chosen

omit [Params] in
lemma fst (z : VR.Pt) (n) :
    (movie n z).1 = A.mat (Room.world.here z) (Chosen.flight.F n).1 := rfl

end

wvariable FinalInsertion.Tuned

lemma tick_mean {f} (h : (score true).stack.pref 17 f) :
    A.avg 17 f = ((score true).cell 16).avg f := by
  have e : ((score true).cell 16).slow (A.avg 17 f) := by
    refine Score.slow_iff.mpr fun i hi => ?_
    rcases Master.slot_eq_last.mp hi with rfl | rfl
    · exact A.indep_avg ..
    · exact (Rehearsal.dark_indep h).avg _
  exact e.symm.trans ((Score.commute_avg (F := A.avg 17)
    (fun k _ => A.avg_comm _ _) _).symm.trans (Score.indep_avg rfl _))

wvariable Agreement

lemma mean {z} (hz : z ∈ Room.world.S) :
    intervalIntegral 0 1 (fun a => (movie 17 (Warp.spin z a)).1) = (movie 16 z).1 := by
  have ok := Tuned.ok true
  simp only [Warp.spin_eq, fst]
  rw [← ok.world.avg_mat _ 17 hz]
  congr 1
  refine Eq.trans ?_ (Agreement.path.mean ok 16)
  exact Matrix.ext fun i j => tick_mean ((Agreement.path.pref ok 17).1 i j)

lemma invariant {z} (hz : z ∈ Room.world.S) (a) :
    (movie 16 (Warp.spin z a)).1 = (movie 16 z).1 := by
  rw [Warp.spin_eq, fst, fst]
  have ok := Tuned.ok true
  have g := (Agreement.path.pref ok 16).1
  exact Matrix.ext fun i j => ok.world.indep_iff.mp ((g i j).1 17 le_rfl) z hz a

lemma probe {z} (hz : z ∈ Room.world.S) (n a) :
    (movie n (VR.cycle z a)).1 = (movie n z).1 := by
  rw [Warp.cycle_eq, fst, fst]
  have ok := Tuned.ok true
  have g := (Agreement.path.pref ok n).1
  exact Matrix.ext fun i j => ok.world.indep_iff.mp (Rehearsal.dark_indep (g i j)) z hz a

end Rotation

/-! ## Chosen flight reads actual doses -/

namespace Palace

open scoped Rules

lemma enters (i) : node i.castSucc = (slot i).castSucc := rfl
lemma leaves (i) : node i.succ = (slot i).succ := rfl

lemma level (i) : 2 ≤ node i := by simp [node, Fin.le_def]

variable [Scale]

lemma ax (j) : Leader.d (e j) = d j := rfl

section
wvariable Room Writer Radio Chosen

abbrev showAt := Leader.panel movie

end

open Leader (hot watch Faint)
variable [p : Params]
variable {j : Port} {x : AsymptoticVector3} {z : Stop} {t : 𝓡}
variable {θ η : Ang} {i : I} {r : Part}

section
wvariable Lights

lemma depth_one (ht : t ∈ stage) : 1 ≤ depth t :=
  (Lights.ready (.port 0)).rV t ht

lemma red (h : t ∈ hot) : t ∈ late :=
  ⟨Lights.watch h.1, le_of_lt h.2⟩

end

/-! ### Shift comparison for the curtain -/

section
wvariable InsertionBounds HarmonicTransfer.Material.Farm LaunchLabels.Address
  WindingPlacement.Interlude Screen GridOK HarmonicTransfer.FarApart

lemma pet {y : Stop} (t) (v : y.1 2 = z.1 2)
    (h : ‖y.1 - z.1‖ ≤ (VR.κ 0.981)⁻¹) (a : ‖y.2 - z.2‖ ≤ (VR.κ 0.981)⁻¹) :
    (hall j).Pet t z y := by
  have u : ‖(y.1 - z.1) 2‖ = 0 := by simp [v]
  have w := (norm_hor_le _).trans h
  have l : (VR.κ 0.981)⁻¹ ≤ kp (-0.979) := by tfast
  exact ⟨⟨w.trans l, u.trans_lt (inv_pos.mpr (Launch.K.z_pos t))⟩,
    w.trans l, by rw [u]; tfast,
    fun i _ => (norm_le_pi_norm (y.2 - z.2) i).trans (a.trans l)⟩

end

/-! ### Reading the masks for the slot tests -/

section
open Vertical
wvariable Location StationLaw Apt.Keeper

lemma bulb (hx : x ∈ U j) (through : η ∈ Panel.fiber (slot i) θ) :
    Apt.Recipe.lit i (x, η) = Apt.Recipe.lit i (x, θ) :=
  (Apt.Keeper.lights i).early x (space j hx) η θ
    fun k h => through k fun eq => ne_of_lt h (congrArg Fin.castSucc eq)

end

wvariable Exhibit

abbrev seat := roll lastDose

section
wvariable Cheque

omit [Exhibit] in
lemma lit_tilt (hz : z.1 ∈ U j) (hr : r.strong)
    (lit : Apt.Recipe.lit r.place z ≠ 0) :
    ‖Marker.tilt (slot r.place) (z.1 2)‖ = ‖α⁻¹‖ := by
  obtain ⟨_, sign, _⟩ := Cheque.check lastDose hz lit
  have slope := sign.here.slope r le_rfl
  change Marker.tilt _ _ = _ at slope
  rw [slope, Stamp.strong_slope hr, norm_neg, norm_inv, norm_inv, (sign.good.sight r).norm_α]

wvariable HarmonicTransfer.FarApart

lemma weak (hz : z.1 ∈ U j) (hr : ¬ r.strong)
    (lit : Apt.Recipe.lit r.place z ≠ 0) :
    ‖(seat z).dose r.place‖ ≤ (ShearAmplifier.cap 719)⁻¹ := by
  cases r with
  | brush k => exact ((Cheque.ordinary Exhibit.budget _ z hz).brush k).trans (by tfast)
  | kick =>
    obtain ⟨s, sign, _⟩ := Cheque.check lastDose hz lit
    obtain ⟨m, h⟩ := sign.kick rfl
    have h := h z (Close.refl _)
    change ‖(roll lastDose z).dose _‖ ≤ _
    rw [h.1]
    trop [h.2.1, sign.good.lens.kick z.1 hz]
  | _ => exact (hr rfl).elim

end

/-! ### Agreement and costs -/

section
wvariable Cheque StationLaw Lights HarmonicTransfer.FarApart Haul.Shipper

lemma guarantees (hz : z.1 ∈ U j) : TraceOK j z.1 (seat z) :=
  Exhibit.budget.trace hz

lemma det (hz : z.1 ∈ U j) (ht : t ∈ stage) (n) : ((hall j).F seat z n t).det = 1 :=
  ((guarantees hz).path n).det _ ht

end

wvariable Location StationLaw Agreement

lemma match_frame (hz : z.1 ∈ U j) (ht : t ∈ stage) (n) :
    movie (node n) (t, z) = traceAt j z.1 (seat z) n t :=
  (chosen_read hz ht (level n)).trans (Exhibit.align n j z hz t ht)

wvariable Screen WindingPlacement.Interlude

lemma displayF (hx : x ∈ U j) (ht : t ∈ stage) (n θ) :
    (showAt x).F (node n) θ t = (hall j).F seat (x, θ) n t :=
  congrArg Prod.fst (match_frame hx ht n)

abbrev F (z : VR.Pt) := (movie 16 z).1
abbrev J (z : VR.Pt) := (movie 17 z).1
abbrev flash (j z) := (hall j).stroke seat z 14

lemma pre (hz : z.1 ∈ U j) (ht : t ∈ stage) :
    F (t, z) = (hall j).F seat z 14 t :=
  displayF hz ht 14 _

wvariable Cheque Lights HarmonicTransfer.FarApart Haul.Shipper

lemma displayK (hx : x ∈ U j) (ht : t ∈ stage) (n θ) :
    (showAt x).K (node n) θ t = ((hall j).F seat (x, θ) n t)⁻¹ᵀ := by
  rw [Vertical.Panel.K, displayF hx ht, inv_of_det_one (det hx ht n)]

lemma price (hz : z.1 ∈ U j) (ht : t ∈ stage) (n) :
    ‖(movie (node n) (t, z)).1‖ ≤ VR.bill 813 := by
  rw [match_frame hz ht]
  exact ((guarantees hz).cost n _ ht).trans (by tfast)

lemma fee (hz : z.1 ∈ U j) (ht : t ∈ stage) (n) :
    ‖Leader.strain (movie (node n) (t, z))‖ ≤ spn 1.063 / depth t := by
  rw [match_frame hz ht]
  exact (guarantees hz).fee n _ ht

lemma displayB (hx : x ∈ U j) (ht : t ∈ stage) (n θ v) :
    (showAt x).B (node n) θ t *ᵥ v = ((seat (x, θ)).strength n • d j) ⨯₃ v := by
  change DifferentialLayer.beta (movie _ _) *ᵥ _ = _
  rw [match_frame hx ht]
  exact (guarantees hx).spin n t ht v

lemma width (hx : x ∈ U j) (ht : t ∈ stage) (n θ) :
    ‖(showAt x).F (node n) θ t *ᵥ d j‖ ≤ ShearAmplifier.cap 699.99 := by
  rw [displayF hx ht]
  exact ((guarantees (z := (x, θ)) hx).width n t ht).trans
    (div_le_self (Real.exp_pos _).le (depth_one ht))

/-!
## Slot tests

Through the whole fiber the signed mask suffices: where unlit,
the pulse is zero; where lit, the stamp identifies the regime.
Brush and kick charged by the faint condition; strong shots by
late wedge estimates; final tilted shot by the tuned test. Here
the geometry is sold already at actual aperture strengths,
including tapers.
-/

section
open Vertical

lemma faint (hx : x ∈ U j)
    (small : ∀ η ∈ Panel.fiber (slot i) θ, ‖(seat (x, η)).dose i‖ ≤ (ShearAmplifier.cap 719)⁻¹) :
    Faint (showAt x) (e j) (slot i) hot θ := by
  intro η through t h
  rw [← enters, ← leaves, ax]
  have ht := (red h).1
  have w := width hx ht i.succ η
  refine (mul_le_mul (b := (ShearAmplifier.cap 719)⁻¹) ?_ w
    (norm_nonneg _) (by tfast)).trans (by tfast)
  rw [norm_matrix_le_iff_asymptoticUnitVec]
  intro k
  rw [Matrix.sub_mulVec, displayB hx ht, displayB hx ht, Address.strength_succ]
  rw [add_smul, map_add, LinearMap.add_apply, add_sub_cancel_left]
  have e : ‖d j‖ = 1 := norm_axis (StationLaw.unit _)
  trop [small η through, e]

end

wvariable FinalInsertion.Tuned Audience Apt.Keeper

section
open Vertical

lemma focused (hx : x ∈ U j)
    (lit : Apt.Recipe.lit 14 (x, θ) ≠ 0) :
    (showAt x).Focused watch (e j) (Marker.focus (x 2)) hot θ := by
  refine ⟨?_, chosen_tuned hx lit⟩
  rw [show ({16, 17} : Set _) = node '' {14, 15} from (image_pair node 14 15).symm]
  rintro _ ⟨n, hn, rfl⟩ η through t h
  rw [displayK hx (red h).1]
  obtain ⟨_, sign, _⟩ := Cheque.check lastDose hx ((bulb hx (i := 14) through).trans_ne lit)
  exact (Exhibit.budget.program j).tilt (z := (x, η)) hx sign n hn t (red h)

wvariable Issued

lemma clocked (hx : x ∈ U j) (hr : r.strong)
    (lit : Apt.Recipe.lit r.place (x, θ) ≠ 0) :
    (showAt x).Clocked (slot r.place) hot θ (fun k => Stage.reed.slope k (x 2)) := by
  have hi : slot r.place < 16 := Apt.slot_strict (Fin.castSucc_lt_last _)
  refine ⟨⟨ne_of_gt (Apt.slot_low _), hi.ne⟩, ?_, ?_⟩
  · intro k hk
    rw [(Apt.slot_single _).mp hk, Issued.reed, (tick_mid _ _).2]
    exact lit_tilt hx hr lit
  · rw [← enters, ← leaves]
    rw [← Set.image_pair]
    rintro _ ⟨n, hn, rfl⟩ η through t h
    obtain ⟨s, sign, _⟩ := Cheque.check lastDose hx ((bulb hx through).trans_ne lit)
    have w := (Exhibit.budget.program j).strong (z := (x, η)) hx hr sign n hn t (red h)
    rw [displayF hx (red h).1, displayK hx (red h).1]
    exact ⟨w.1.horiz, w.1.lower, w.2⟩

lemma test (j) (i) :
    Leader.Test Stage.reed Marker.focus (e j) (U j) (slot i) movie where
  price x hx θ t ht := by
    rw [← leaves]
    have pos := lt_of_lt_of_le zero_lt_one (depth_one ht)
    exact (fee hx ht _).trans (div_le_div_of_nonneg_right (by tfast) pos.le)
  axial x hx θ t ht := by
    rw [← leaves, ax]
    change (showAt x).B _ _ _ *ᵥ _ = _
    rw [displayB hx (Lights.watch ht)]
    simp
  slots x hx θ := by
    by_cases h : Apt.Recipe.lit i (x, θ) = 0
    · refine .inl (faint hx ?_)
      intro η through
      have zero : (seat (x, η)).dose i = 0 := by
        by_contra a
        exact Exhibit.budget.mask (site hx) a ((bulb hx through).trans h)
      rw [zero, norm_zero]
      tfast
    induction i using Fin.lastCases with
    | last => exact .inr (.inr ⟨rfl, focused hx h⟩)
    | cast i =>
      obtain ⟨r, rfl⟩ := Part.index_bij.2 i
      by_cases hr : r.strong
      · exact .inr (.inl (clocked hx hr h))
      · exact .inl (faint hx fun _ through => weak hx hr ((bulb hx through).trans_ne h))

end

open Warp

lemma tilt (hz : z.1 ∈ U j) (ht : t ∈ stage) :
    Tilt (island j) t (F (t, z)) (J (t, z)) ((flash j z).l onset t) := by
  have a := (Exhibit.budget.program j).horizontal hz ht
  have post : J (t, z) = (flash j z).child onset t :=
    (displayF hz ht 15 _).trans (congrFun ((seat z).film_succ _ _ _ 14) t)
  rw [pre hz ht, post]
  have vol := det hz ht 14
  have adj := (inv_of_det_one vol).symm
  refine ⟨rfl, ?_, ?_, ?_⟩
  · exact ((guarantees hz).stroke 14).l_tan ((Lights.ready _).long_ok hz).mem ht
  · have e (l) : sense (island j) l = ShearAmplifier.probe * (mk3 (island j).e 0 ⬝ᵥ l) := by
      simp [sense, dotProduct_hor]
    rw [turn, turn, adj, e]
    exact a.1
  · rw [turn, adj]
    exact fun h => a.2 (Lights.fringe ⟨ht, h⟩)

wvariable GridOK PortMandate

lemma seen (j) : Seen (island j) F J where
  tilt _ hz := ⟨_, tilt hz.2.1 hz.1⟩
  relative := by
    rintro ⟨t, z⟩ hz ⟨s, y⟩ hy e v h a
    change s = t at e
    subst s
    rw [pre hz.2.1 hz.1, pre hy.2.1 hy.1]
    exact ((Exhibit.budget.program j).moves hz.2.1 hz.1 (pet t v h a) 14).near
  volume _ hz := by rw [pre hz.2.1 hz.1]; exact det hz.2.1 hz.1 14
  price _ hz := max_le (price hz.2.1 hz.1 14) (price hz.2.1 hz.1 15)
  invariant _ hz := Rotation.invariant (place hz.2.1 hz.1)
  mean _ hz := Rotation.mean (place hz.2.1 hz.1)
  probe _ hz a :=
    let here := place hz.2.1 hz.1
    ⟨Rotation.probe here _ a, Rotation.probe here _ a⟩
  support z hz h := by
    have hw := space j hz.2.1
    refine Leader.Forecast.high_active (i := 16) (d := true) (θ := z.2.2) hw ?_ (by decide)
    by_contra off
    exact h (congrArg Prod.fst (Leader.Forecast.empty hw off z.1 hz.1))

lemma visible : Visible Chosen.flight.F := by
  rintro (_ | _ | _) h
  · exact seen _
  · cases h
  · cases h

end Palace

/-! ## Elegant chamber and shear test -/

public theorem elegant :
    WStep (HarmonicTransfer.FarApart GridOK Location StationLaw Issued Tuned
      Lights Audience PortMandate Haul.Shipper Cheque Apt.Keeper
      Exhibit Agreement YardLaws MarkerLaw Master.Law LongitudeLaw)
      (Curtain Hangs : Elegant) := by
  filter_upwards [eventually_isSeparated] with p h
  intros
  obtain ⟨c, hangs, moves⟩ := Warp.hang (Tuned.ok true).world _ Palace.visible
  refine ⟨c, hangs, ⟨?_⟩⟩
  intro s h
  have slip := moves s h
  cases s with
  | beacon | ordinary => cases h
  | port j =>
    refine ⟨?_, slip, ?_⟩
    · intro i hi _
      obtain ⟨n, rfl⟩ := Apt.of_slot (j := i) hi
      exact Palace.test j n
    · intro x hx θ I C slit
      refine ⟨0, RankOneShear.Shear.zero, fun t ht => ?_⟩
      have hs := Lights.watch ⟨Lights.turn.trans ht.2.1, ht.2.2⟩
      rw [sub_zero, norm_smul]
      have tiny := mul_le_mul slit.small
        (Palace.fee (z := (x, θ)) hx hs 15) (norm_nonneg _) (Real.exp_pos _).le
      exact tiny.trans (by trop [Palace.depth_one hs])

end PressureFeedback.ShearAmplifier.Sharp

end

end OAI.MathematicalPhysics.NavierStokes
