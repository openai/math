module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Loom.Reels
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Meter
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Apt.Show
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Cell.FamilyPorts
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Sharp.SymbolAlgebra
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Sharp.SharpRegister
import OAI.Analysis.AsymptoticField.BoundsOnDiscs
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.BillsOnJetOnlyBoxes
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Ports.Timing

/-!
# Quote the prescribed branch

Apply through-position estimates to hypothetical full shots.
In the full-stage view include sharp temporal arcs; with the
tight spatial lines these give stored regularity. In the suffix
view charge the billed width. The clipped tensor reads the terminal
functional. On realized shots it agrees with actual film color
(used in Airplay).
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.GaugeSpace
open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.ShearAmplifier

open Analysis.AsymptoticField Set
open scoped FastCol
open scoped Matrix Matrix.Norms.Elementwise Estimates FastMatrix

namespace Terminal
open Cell Matrix
open scoped Costs

variable [Scale]

/-! ## Stress through a point -/

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] {U : Set X}

private lemma stress_ni {s : X → State} {z : X → Spot} {r : X → GramTriple}
    (hz : NearlyInternalOn z U) (hs : NearlyInternalOn s U)
      (hr : NearlyInternalOn r U) (v : ∀ x ∈ U, (r x).Valid) :
    NearlyInternalOn (fun x => (z x).tensor (s x) (r x)) U := by
  have x := GramTriple.reg_X.ni.comp hr v
  have y := GramTriple.reg_Y.ni.comp hr v
  have q := hs.fst.fst.fst
  have a := hs.fst.snd.smul hz.fst.snd
  have b := (q.smul hz.fst.fst).sub (hs.fst.fst.snd.smul a)
  have u (i) : NearlyInternalOn (fun t => (z t).u (s t) (r t) i) U :=
    ((x.apply i).smul b).add ((y.apply i).smul a)
  have o {f g : X → AsymptoticVector3} (h : NearlyInternalOn f U) (k : NearlyInternalOn g U) :
      NearlyInternalOn (fun t => DifferentialLayer.odot (f t) (g t)) U :=
    (h.vecMulVec k).add (k.vecMulVec h)
  have l := NearlyInternalOn.pi (fun i => (u i).cre)
  have m := NearlyInternalOn.pi (fun i => (u i).cim)
  exact ((o l l).add (o m m)).add ((energy_ni hz.snd.fst).smul
    (o (hz.snd.snd.fst.smul (q.smul x)) (hz.snd.snd.snd.smul (q.smul x))))

private lemma stress_disc {s : 𝓡 → State} {z : 𝓡 → Spot} {r : 𝓡 → GramTriple}
    (hz : Disc z) (hs : Disc s) (hr : Disc r) (d : Disc (fun t => (r t).D⁻¹)) :
    Disc (fun t => (z t).tensor (s t) (r t)) := by
  have leg {v} (h : Disc v) : Disc (fun t => (r t).proj (v t)) :=
    h.sub ((GramTriple.disc_axial hr d h).smul hr.snd)
  have x := leg hr.fst.fst
  have y := leg hr.fst.snd
  have q := hs.fst.fst.fst
  have a := hs.fst.snd.smul hz.fst.snd
  have b := (q.smul hz.fst.fst).sub (hs.fst.fst.snd.smul a)
  have u (i) : Disc (fun t => (z t).u (s t) (r t) i) :=
    ((x.apply i).smul b).add ((y.apply i).smul a)
  have o {f g : 𝓡 → AsymptoticVector3} (h : Disc f) (k : Disc g) :
      Disc (fun t => DifferentialLayer.odot (f t) (g t)) :=
    .of_entry fun i j => ((h.apply i).mul (k.apply j)).add ((k.apply i).mul (h.apply j))
  have l := Disc.pi (fun i => (u i).map cre)
  have m := Disc.pi (fun i => (u i).map cim)
  exact ((o l l).add (o m m)).add ((energy_disc hz.snd.fst).smul
    (o (hz.snd.snd.fst.smul (q.smul x)) (hz.snd.snd.snd.smul (q.smul x))))

attribute [local trop_rule] norm_vecMulVec_le

private lemma norm_stress {u : State} {z : Spot} {r : GramTriple} {C : ℝ}
    (h : 1 ≤ C) (hs : ‖u‖ ≤ C) (hz : ‖z‖ ≤ C) (hr : ‖r‖ ≤ C) :
    ‖z.tensor u r‖ ≤ C ^ 8 := by
  have x : ‖r.X‖ ≤ C := (r.norm_proj _).trans (by unfold GramTriple.x; trop [hr])
  have y : ‖r.Y‖ ≤ C := (r.norm_proj _).trans (by unfold GramTriple.y; trop [hr])
  have q : ‖u.Q‖ ≤ C := by unfold State.Q PlaneKinematics.Shape.Q; trop [hs]
  have b (i) : ‖z.u u r i‖ ≤ C ^ 4 := by
    simp only [Spot.u, Spot.v, Spot.r, State.D,
      PlaneKinematics.Shape.D, State.η, PlaneKinematics.Shape.η]
    trop [q, h, hs, hz, x, y, norm_le_pi_norm r.X i, norm_le_pi_norm r.Y i]
  have l : ‖cre ∘ z.u u r‖ ≤ C ^ 4 :=
    (pi_norm_le_iff_of_nonempty _).mpr fun i => (norm_cre_le _).trans (b i)
  have m : ‖cim ∘ z.u u r‖ ≤ C ^ 4 :=
    (pi_norm_le_iff_of_nonempty _).mpr fun i => (norm_cim_le _).trans (b i)
  unfold Spot.tensor SeedResponse.energy DifferentialLayer.odot Spot.f Spot.P Spot.edge
  trop [h, l, m, x, q, hz, SeedResponse.norm_cEnergy z.2.1]

variable [p : Params]

/-- Witnesses at an input cell. -/
structure Plate (f : Focus) (s : Cell.Path) (k : Bool) (t : 𝓡) (r : GramTriple) : Prop where
  valid : r.Valid
  shape : r.shape = (s t).1
  ni : NearlyInternal (point f s k t)

namespace Plate

variable {f : Focus} {s : Cell.Path} {k : Bool} {t : 𝓡} {r : GramTriple}
variable (h : Plate f s k t r)
include h

private lemma angle : NearlyInternalOn (fun y => (point f s k t y).tensor (s t) r) (uIcc 0 1) :=
  stress_ni (h.ni.mono (subset_univ _)) (.const _) (.const _) (fun _ _ => h.valid)

lemma price {C : ℝ} (cheap : 1 ≤ C)
    (hp : ∀ y, ‖point f s k t y‖ ≤ C) (hs : ‖s t‖ ≤ C) (hr : ‖r‖ ≤ C) :
    ‖Apt.tensor f s k t r‖ ≤ C ^ 8 := by
  have g := norm_intervalIntegral_le h.angle (fun y _ => norm_stress cheap hs (hp y) hr)
  change ‖clip f.time k t • intervalIntegral 0 1 (fun y => (point f s k t y).tensor (s t) r)‖ ≤ _
  trop [g, show ‖clip f.time k t‖ ≤ 1 from clip_small, cheap]

private lemma observe
    {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    [ModelVectorSpace E E₀] (L : AsymptoticMatrix3 →ₗ[𝓡] E) :
    L (Apt.tensor f s k t r) =
      clip f.time k t • intervalIntegral 0 1 (fun y => L ((point f s k t y).tensor (s t) r)) := by
  rw [Apt.tensor, map_smul]
  exact congrArg _ (intervalIntegral_clm h.angle L.toContinuousLinearMap).symm

variable [Separated p] [VelocityTheory]

lemma plane :
    (Apt.tensor f s k t r)ᵀ = Apt.tensor f s k t r ∧ Apt.tensor f s k t r *ᵥ r.d = 0 := by
  have g (z) := VelocityTheory.law.tensor z h.valid h.shape
  constructor
  · exact (h.observe (transposeLinearEquiv _ _ 𝓡 𝓡).toLinearMap).trans
      (congrArg _ (intervalIntegral_congr fun _ _ => (g _).1))
  · refine (h.observe ((mulVecBilin 𝓡 𝓡).flip r.d)).trans ?_
    rw [intervalIntegral_eq_zero_of_uIcc ?_, smul_zero]
    exact fun _ _ => (g _).2.1

lemma read (M : AsymptoticMatrix3) (trace : M.trace = 0) :
    (Mᵀ * Apt.tensor f s k t r).trace =
      clip f.time k t * sample f (s t) (battery.mode f s k t) (r.dshape M) :=
  (h.observe (traceLinearMap _ 𝓡 𝓡 ∘ₗ LinearMap.mulLeft 𝓡 Mᵀ)).trans
    (congrArg _
      (intervalIntegral_congr fun _ _ => (VelocityTheory.law.tensor _ h.valid h.shape).2.2 _ trace))

end Plate

lemma disk_tensor {f : 𝓡 → Focus} {s : 𝓡 → Cell.Path} {k} {t : 𝓡 → 𝓡} {r : 𝓡 → GramTriple}
    (h : ∀ z, ‖z‖ < 1 → Plate (f z) (s z) k (t z) (r z))
    (clipDisk : Disc (fun z => clip (f z).time k (t z)))
    (stress : ∀ y, Disc (fun z => point (f z) (s z) k (t z) y))
    (state : Disc (fun z => s z (t z))) (d : Disc (fun z => (s z (t z)).D⁻¹))
    (frame : Disc r) :
    Disc (fun z => Apt.tensor (f z) (s z) k (t z) (r z)) := by
  have d' : Disc (fun z => (r z).D⁻¹) := d.congr fun z hz => by
    rw [State.D, ← (h z hz).shape]; rfl
  exact clipDisk.smul (.ci (fun y _ => stress_disc (stress y) state frame d')
    (fun z hz => (h z hz).angle))

lemma ni_tensor {f : X → Focus} {s : X → Cell.Path} {k} {t : X → 𝓡} {r : X → GramTriple}
    (h : ∀ z ∈ U, (r z).Valid)
    (ni : NearlyInternalOn (fun z => clip (f z).time k (t z)) U)
    (stress : NearlyInternalOn (fun p => point (f p.1) (s p.1) k (t p.1) p.2) (U ×ˢ univ))
    (state : NearlyInternalOn (fun z => s z (t z)) U) (frame : NearlyInternalOn r U) :
    NearlyInternalOn (fun z => Apt.tensor (f z) (s z) k (t z) (r z)) U :=
  ni.smul (.intervalIntegral_const (stress_ni
    (stress.mono (prod_mono Subset.rfl (subset_univ _)))
    (state.comp NearlyInternalOn.id.fst (fun _ h => h.1))
      (frame.comp NearlyInternalOn.id.fst (fun _ h => h.1))
    (fun _ hx => h _ hx.1)))

/-! ## Late price -/

variable [Separated p]

private lemma late_cost {f : Focus} {u : State} {g : Row}
    (hf : (full f).OK) (hu : LateOK u)
    (hg : Loop g) (price : ∀ y, ‖g y‖ ≤ cap 710) (y) :
    ‖spot (full f).bed u g y‖ ≤ cap 800.1 := by
  have pitch : (harmonic 1).ν = mu := by simp [harmonic]
  have bed := (full f).bed_ok
  have loop : Loop ((full f).bed.charge g) := bed.loopEdge.smul hg
  have fee (σ) (hσ : sign σ) :
      ‖R (full f).bed u (harmonic 1) σ ((full f).bed.charge g) y‖ ≤ cap 800.1 := by
    have d := Laplace.duct bed hu.pos (pitch.symm ▸ mu_pos) hσ
    have src (y) : ‖(full f).bed.charge g y‖ ≤ cap 742 := by
      unfold Bed.charge
      trop [hf.norm_edge y, price y]
    refine (d.bound loop src y).trans ?_
    rw [Pitch.k, pitch]
    trop [hu.norm]
  unfold spot amplitudes
  trop [fee 1 (.inl rfl), fee (-1) (.inr rfl), hf.cost, hf.norm_P y,
    hf.norm_edge y, price y]

lemma Late.price [BatteryTheory] {f a b s k t r}
    (hl : Late f a b s) (ht : t ∈ Icc a b) (h : Plate f s k t r)
    (hr : ‖r‖ ≤ cap 800.1) : ‖Apt.tensor f s k t r‖ ≤ cap 801.8 := by
  obtain ⟨loop, g⟩ := hl.bright k ht
  have u := hl.peak.late t ht
  refine (h.price (by trop) (late_cost (full_ok hl.peak.focus) u loop ?_) ?_ hr).trans (by trop)
  · obtain ⟨lo, hi⟩ := weight_price f.time k t
    exact fun y => by trop [g.bound y, lo, hi]
  · have packed := pack_bound u
    unfold Sharp.Packed at packed
    trop [packed]

end Terminal

namespace Loom
open KernelSynthesis LocalProgram PressureLaw Sharp Cadence
open BufferedCylinder (Day Hall)
open Filter Topology
open Terminal

-- Work under common stage hypotheses.

variable [Scale] [Params]
variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act] [Encore]
  [Material.Farm] [LaunchLabels.Address] [WindingPlacement.Interlude]
variable [FinalInsertion.InsertionBounds] [Screen]
variable [Switch] [Kit] [Releases]
variable [FinalInsertion.Collars]
variable [Lights] [Commissioned] [HarmonicTransfer.FarApart]

omit [FinalInsertion.Collars] in
lemma booked_tip {i x} (j) (hx : x ∈ U i) :
    Focused (aim i j x) (tip i j x) late ∧
      ∀ t ∈ stage, ‖(tip i j x t).T‖ ≤ ShearAmplifier.cap 731 * bp ^ 2 :=
  trace_full i x hx (run i j x) (Long.ordinary j hx) _
    (Commissioned.good i j) (run_plate ..)

variable [GridOK] [BufferedCylinder.Dates] [FinalInsertion.Haul.Shipper] [Audience]
    [FinalInsertion.StationLaw] [Notice]

omit [FinalInsertion.Haul.Shipper] [Audience] [FinalInsertion.StationLaw] in
public lemma tardy {i x} (j) (hx : x ∈ U i) :
    Terminal.Late (aim i j x) afterAt finish (tip i j x) := by
  have h := schedule j hx
  exact ⟨focus_pre h, focus_post h, gateB_short,
    (booked_tip j hx).1.mono hear_late⟩

/-!
## Tight plots and suffix plots

Over the full reel use a smaller uniform label width. On the shared
part use short-path comparisons. In deep times the horizontal
normal dominates even the steep slope; coupled near-by frames
keep depths and normal lengths stable in valuation.

Together these allow discs on the whole plot (not just
pointwise widths) with the variation needed for the cell charges.
-/

namespace Plot

structure Tests (l : Line) (s : Cell.Span) : Prop where
  state (t) : t ∈ s.I → Disc (fun z => here l z t)
  frame (t) : t ∈ s.I → Disc (fun z => terminalF l.i l.j (y l z) t)
  close (t) : t ∈ s.I → ∀ z, ‖z‖ < 1 → Favors s t (here l 0 t) (here l z t)

omit [BufferedCylinder.Day] [Hall] [Cadence.Act] [Encore] [Material.Farm]
    [LaunchLabels.Address] [WindingPlacement.Interlude] [FinalInsertion.InsertionBounds]
    [Screen] [Switch] [Kit] [Releases] [FinalInsertion.Collars] [Lights] [Commissioned]
    [GridOK] [BufferedCylinder.Dates] [FinalInsertion.Haul.Shipper] [Audience]
    [FinalInsertion.StationLaw] [Notice] in
private lemma horizontal {e F r} (h : Arena.High e F r)
    {q : Address} (g : q.Ordinary) (i : Slot) :
    ‖normalOf F (q.k e i.castSucc)‖ = ‖normalOf F (EW e)‖ := by
  have b : 1 ≤ ‖normalOf F (EW e)‖ * H e F := by
    simpa [Sharp.H, h.unit] using h.lower (EW e) (EW e)
  rw [q.k_cast, add_height, normalOf, Matrix.mulVec_add, Matrix.mulVec_smul]
  trop [b, g.slope i, h.floor, h.h, h.d, h.z_le]

variable (l : Line) {z t : 𝓡}

omit [Lights] [Commissioned] [GridOK] [BufferedCylinder.Dates] [FinalInsertion.Haul.Shipper]
    [Audience] in
lemma clear (hz : ‖z‖ < 1) : Cell.Tempered (focus l 0) (focus l z) :=
  ⟨(move l (Notice.axis _) hz.le).trans (by tfast),
    (move l (Notice.lens _) hz.le).trans (by tfast),
    (move l (Notice.peak _) hz.le).trans (by trop [])⟩

private abbrev pose z := Short.pose l.i l.j (y l z)

omit [FinalInsertion.Collars] [GridOK] [BufferedCylinder.Dates] [FinalInsertion.Haul.Shipper]
    [Notice] in
private lemma compare (s) (hz : ‖z‖ < 1) (ht : t ∈ Short.screenTime) :
    Favors s t (pose l 0 t) (pose l z t) :=
  favors (((chord l hz.le).likes _ ht).mono (by tfast))
    (((chord l hz.le).clock _ ht).trans (by trop))

omit [FinalInsertion.Collars] [GridOK] [BufferedCylinder.Dates] [FinalInsertion.Haul.Shipper]
    [Audience] [Notice] in
private lemma sync (hz : ‖z‖ < 1) (ht : t ∈ (scene l.i).c.S) :
    here l z t = pose l z t := (Short.sync _ (stays l hz.le)).shape ht

omit [FinalInsertion.Collars] [GridOK] [BufferedCylinder.Dates] [FinalInsertion.Haul.Shipper]
    [Notice] in
private lemma shared (s) (hz : ‖z‖ < 1) (ht : t ∈ (scene l.i).c.S) :
    Favors s t (here l 0 t) (here l z t) := by
  rw [sync l (by simp) ht, sync l hz ht]
  exact compare l s hz ((ready _).ok.sub' ht)

omit [GridOK] [BufferedCylinder.Dates] [FinalInsertion.Haul.Shipper] in
lemma suffix_tests : Tests l (Terminal.span afterAt finish) where
  close _ ht _ hz := shared l _ hz (hear_shared _ ht)
  frame _ ht := ((fan l).film 14 _ (Short.suffix_play ht)).congr fun _ hz =>
    (Short.sync_F _ (stays l hz.le) 14 ht).symm
  state _ ht := ((fan l).focus (mount _ _) (fun _ hz _ hu =>
    (compare l Apt.showtime hz hu).same) (Short.suffix_play ht)).congr
    fun _ hz => (sync l hz (hear_shared _ ht)).symm

/-! ## Full stage -/

private structure Narrow : Prop where
  disc (t : 𝓡) : t ∈ stage → Disc (fun z => rootPath (y l z) t)
  shift (t z : 𝓡) : ‖z‖ < 1 → y l z - y l 0 ∈ (scene l.i).shift t

private abbrev strip z := Long.clip l.i l.j (y l z)
omit [FinalInsertion.Collars] [Lights] [GridOK] [BufferedCylinder.Dates]
    [FinalInsertion.Haul.Shipper] [Audience] [Notice] in
private lemma ok (hz : ‖z‖ < 1) : (q l z).Ordinary := Long.ordinary _ (stays l hz.le)
omit [Hall] [Encore] [WindingPlacement.Interlude] [FinalInsertion.InsertionBounds] [Screen]
    [Releases] [FinalInsertion.Collars] [Lights] [Commissioned] [GridOK]
    [BufferedCylinder.Dates] [FinalInsertion.Haul.Shipper] [Audience] [Notice] in
private lemma atZero : y l 0 ∈ U l.i := stays l (show ‖(0 : 𝓡)‖ ≤ 1 by simp)

section

omit [FinalInsertion.Collars] [GridOK] [BufferedCylinder.Dates] [FinalInsertion.Haul.Shipper]
    [Audience] [Notice]

private lemma high (hz : ‖z‖ < 1) (k) (ht : t ∈ deep) :
    Arena.High (e l.i) ((strip l z k).F t) ((scene l.i).rV t) :=
  (ready _).high (stays l hz.le) (ok l hz) _ ht

private lemma clock (hz : ‖z‖ < 1) (ht : t ∈ deep) :
    ‖(here l z t).T‖ ≤ bp ^ 2 / cap 792 :=
  (ready _).deep_clock (stays l hz.le) (ok l hz) ht

private lemma firm (h : Narrow l) (hz : ‖z‖ < 1) (ht : t ∈ deep) (k) :
    Firm ((strip l 0 k).F t) ((strip l z k).F t) 1 := by
  refine (ready _).deep_couple (atZero l) (ok l (by simp)) (stays l hz.le) (ok l hz) ht ht ?_ _
  have m := (ready _).relative _ (atZero l) _ ht.1 _ (h.shift t _ hz)
  rwa [add_sub_cancel] at m

end

omit [GridOK] [BufferedCylinder.Dates] [FinalInsertion.Haul.Shipper] in
private lemma level_long (h : Narrow l) (k : Slot) (hz : ‖z‖ < 1) (ht : t ∈ stage) :
    ‖(strip l z k.castSucc).K t‖ = ‖(strip l 0 k.castSucc).K t‖ := by
  rcases (ready l.i).cover ht with b | b
  · have e (w) (hw : ‖w‖ < 1) :
        (strip l w k.castSucc).K t = (clip l w k.castSucc).K t :=
      congrArg (fun F => normalOf F ((q l w).k (e l.i) k.castSucc))
        ((Short.sync _ (stays l hw.le)).film _ b)
    rw [e z hz, e 0 (by simp)]
    exact level l k hz.le ((ready _).ok.sub' b)
  · exact (horizontal (high l hz k.castSucc b) (ok l hz) k).trans
      (((firm l h hz b _).co _).trans (horizontal
        (high l (by simp) k.castSucc b) (ok l (by simp)) k).symm)

omit [FinalInsertion.Collars] [GridOK] [BufferedCylinder.Dates] [FinalInsertion.Haul.Shipper]
    [Notice] in
private lemma close_long (h : Narrow l) (ht : t ∈ stage) (hz : ‖z‖ < 1) :
    Favors Apt.showtime t (here l 0 t) (here l z t) := by
  rcases (ready l.i).cover ht with b | b
  · exact shared l _ hz b
  · have f := firm l h hz b 14
    have m := mount l.i α₂
    exact ⟨⟨f.D _, f.Q m⟩, f.likes m _ _, by trop [clock l hz b, clock l (z:=0) (by simp) b],
      fun g => ((shared l Apt.showtime hz ((ready _).late g)).close.2.2 g)⟩

omit [GridOK] [BufferedCylinder.Dates] in
private lemma full (h : Narrow l) : Tests l Apt.showtime := by
  have f : Fan (e l.i) onset stage (fun z => rootPath (y l z)) (q l) :=
    ⟨onset_mem, h.disc, spray l, fun _ hz => Long.good _ (stays l hz.le),
      fun k _ hz _ ht => (level_long l h k hz ht).le⟩
  exact ⟨fun _ ht => f.focus (mount _ _) (fun _ hz _ hu => (close_long l h hu hz).same) ht,
    f.film 14, fun _ ht _ hz => close_long l h ht hz⟩

variable [FinalInsertion.Room] [FinalInsertion.Opened] [FinalInsertion.Location]

omit [BufferedCylinder.Dates] in
lemma tight (i) : ∀ᶠ v in 𝓝 (0 : AsymptoticVector3), ∃ hv : v ∈ roads,
    ∀ j x hx, Tests ⟨i, j, x, hx, v, hv⟩ Apt.showtime := by
  open PortEnvironment in
    have g : ∀ᶠ v in 𝓝 (0 : AsymptoticVector3), ∀ t, ‖v 2‖ < (Era.cap t)⁻¹ := by
      have p : 0 < R₂ nodeV := (Real.exp_pos _).trans_le GridOK.v.lo
      have h : Continuous (fun v : AsymptoticVector3 => ‖v 2‖) := by fun_prop
      have w : 0 < Era.wind⁻¹ := by unfold Era.wind; positivity
      have s : 0 < Era.small⁻¹ := by unfold Era.small; positivity
      filter_upwards [(h.tendsto' 0 0 (by simp)).eventually (gt_mem_nhds (lt_min w s))] with v hv t
      unfold Era.cap
      split <;> exact lt_of_lt_of_le hv (by first | apply min_le_left | apply min_le_right)
  filter_upwards [Foundation.disc i, show roads ∈ 𝓝 0 from steps_nhds, g] with v d hv h
  refine ⟨hv, fun j x hx => full _ ⟨d x (fun _ hz => roads_stay hx hv hz.le), fun t z hz => ?_⟩⟩
  simp only [y, zero_smul, add_zero, add_sub_cancel_left]
  refine ⟨(norm_hor_le _).trans ((steps_smul hz.le hv).1.trans (by tfast)), ?_⟩
  rw [Pi.smul_apply, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hz.le).trans_lt (h t)

end Plot

/-! ## Casting -/

variable [FinalInsertion.Room] [FinalInsertion.Opened] [FinalInsertion.Location]

namespace Quote
open Cell PressureLaw.Index

variable [FinalInsertion.Stage] [FinalInsertion.Gates]
  [FinalInsertion.Marker] [Apt.Recipe] [Apt.Broadcast] [Apt.Casting]
variable [BatteryTheory] [FamilyTheory]

/-- Through a hypothetical full shot: the clipped energy tensor
produced by the cell at the terminal aperture. -/
@[expose] public def stress (k : Bool) (i : Port) (j : CueNo) (x : AsymptoticVector3) (t : 𝓡) :=
  Apt.tensor (aim i j x) (tip i j x) k t (tipTri i j x t)

abbrev IndexPos := 𝓡 × AsymptoticVector3
abbrev base (i : Port) : Set IndexPos := (count CueNo).idx ×ˢ U i
abbrev focus (i) (p : IndexPos) := aim i (decode p.1) p.2
abbrev state (i) (p : IndexPos) := tip i (decode p.1) p.2

variable {i : Port}

def hallView (i : Port) : View IndexPos := ⟨Apt.showtime, base i, ∅, (scene i).width⟩
abbrev rearView (i) := suffix (base i) afterAt finish

omit [GridOK] [BufferedCylinder.Dates] [Audience] [FinalInsertion.Stage] [FinalInsertion.Gates]
  [FinalInsertion.Marker] [Apt.Recipe] [Apt.Broadcast] [Apt.Casting] [BatteryTheory] [FamilyTheory] in
lemma family (i) {s : Cell.Span} (h : s.I ⊆ stage) :
    Familial (base i) s (focus i) (state i) := by
  have a := (Long.store_tip i).idx.ni.comp (S := base i ×ˢ s.I)
    (.prod NearlyInternalOn.id.fst.fst (.prod NearlyInternalOn.id.snd NearlyInternalOn.id.fst.snd))
    (fun _ hp => ⟨hp.1.1, h hp.2, hp.1.2⟩)
  exact ⟨(Notice.panel i).store.idx.ni, a⟩

omit [FinalInsertion.Stage] [FinalInsertion.Gates] [FinalInsertion.Marker] [Apt.Recipe]
  [Apt.Broadcast] [Apt.Casting] [BatteryTheory] [FamilyTheory] [Audience] in
lemma rear (i) : (rearView i).Guided (focus i) (state i) :=
  guided (fun _ h => tardy _ h.2) (family i (hear_play.trans Lights.watch))

omit [BatteryTheory] [FamilyTheory] [Audience] in
lemma ahead (i) : (hallView i).Guided (focus i) (state i) where
  valid := ⟨fun _ h => h.elim, fun t ht d hd =>
    let ⟨g, m⟩ := (ready i).ray t ht d hd; ⟨g.trans (by trop), m⟩⟩
  family := family i Subset.rfl
  run p hp :=
    let h := tardy (decode p.1) hp.2
    Apt.Casting.run hp.2 (Long.ordinary _ hp.2) (full_ok h.peak.focus) h.pre h.post
      (booked_tip _ hp.2).1
  clock p hp t ht := ((booked_tip (decode p.1) hp.2).2 t ht).trans (by trop)
  glides _ h := h.elim
  arcing _ hp _ ht _ hd := trace_arcing hp.2 (Long.ordinary _ hp.2) ht hd

omit [BatteryTheory] [Audience] in
lemma fees (i) : (hallView i).Charges (focus i) (state i) :=
  FamilyTheory.charges (ahead i)

variable (k : Bool) (j : CueNo) {x : AsymptoticVector3} {t : 𝓡}

omit [BufferedCylinder.Day] [Hall] [Cadence.Act] [Encore] [Material.Farm] [LaunchLabels.Address]
  [WindingPlacement.Interlude] [FinalInsertion.InsertionBounds] [Screen] [Releases] [FinalInsertion.Collars]
  [Lights] [Commissioned] [FarApart] [GridOK] [BufferedCylinder.Dates] [FinalInsertion.Haul.Shipper]
  [Audience] [FinalInsertion.StationLaw] [Notice] [FinalInsertion.Room] [FinalInsertion.Opened]
  [FinalInsertion.Location] [FinalInsertion.Stage] [FinalInsertion.Gates] [FinalInsertion.Marker]
  [Apt.Recipe] [Apt.Broadcast] [Apt.Casting] [BatteryTheory] [FamilyTheory] in
lemma encoded : ∃ r ∈ (count CueNo).idx, decode r = j := ⟨_, mem j, decode_encode j⟩

omit [FinalInsertion.Collars] [GridOK] [BufferedCylinder.Dates] [Audience]
  [Notice] [FinalInsertion.Room] [FinalInsertion.Opened] [FinalInsertion.Location]
  [FinalInsertion.Stage] [FinalInsertion.Gates] [FinalInsertion.Marker]
  [Apt.Recipe] [Apt.Broadcast] [Apt.Casting] [BatteryTheory] [FamilyTheory] in
lemma valid (hx : x ∈ U i) (ht : t ∈ stage) : (tipTri i j x t).Valid :=
  (mount i α₂).push ((Long.good j hx 14).det _ ht)

omit [BatteryTheory] [Audience] in
lemma plate (hx : x ∈ U i) (ht : t ∈ stage) :
    Terminal.Plate (aim i j x) (tip i j x) k t (tipTri i j x t) where
  valid := valid j hx ht
  shape := rfl
  ni := by
    obtain ⟨r, e, rfl⟩ := encoded j
    have h := NearlyInternalOn.comp ((fees i).spot k).joint (S := univ)
      (.prod (.const (r, x)) (.prod (.const t) (.id : NearlyInternalOn (id : 𝓡 → 𝓡) _)))
      (fun _ _ => ⟨⟨e, hx⟩, ht, trivial⟩)
    exact h

open scoped Rules in
omit [BufferedCylinder.Day] [Hall] [Cadence.Act] [Encore] [Material.Farm] [LaunchLabels.Address]
  [WindingPlacement.Interlude] [FinalInsertion.InsertionBounds] [Screen] [Switch] [Kit] [Releases]
  [FinalInsertion.Collars] [Lights] [Commissioned] [GridOK] [BufferedCylinder.Dates]
  [FinalInsertion.Haul.Shipper] [Audience] [FinalInsertion.StationLaw] [Notice] [FinalInsertion.Room]
  [FinalInsertion.Opened] [FinalInsertion.Location] [FinalInsertion.Stage] [FinalInsertion.Gates]
  [FinalInsertion.Marker] [Apt.Recipe] [Apt.Broadcast] [Apt.Casting] [BatteryTheory] [FamilyTheory] in
private lemma push {e : AsymptoticVector2} (h : e ⬝ᵥ e = 1) (F : AsymptoticMatrix3) :
    ‖(GramTriple.mount e α₂).push F‖ ≤ ‖F‖ := by
  rw [GramTriple.push, mount_axis, mount_x, mount_y]
  trop [norm_unit h, norm_axis h]

omit [BatteryTheory] [Audience] in
public lemma price (hx : x ∈ U i) (ht : t ∈ stage) : ‖stress k i j x t‖ ≤ cap 812.3 := by
  obtain ⟨r, e, rfl⟩ := encoded j
  have f := fees i
  have p : (r, x) ∈ base i := ⟨e, hx⟩
  refine ((plate k _ hx ht).price (by trop) ((f.spot k).bound _ p t ht) ?_ ?_).trans (by trop)
  · exact (le_max_left _ _).trans (((ahead i).packed.bound _ p t ht 0).trans (by trop))
  · exact (push (ready _).unit _).trans
      (((Long.trace _ hx).cost 14 t ht).trans (by trop))

omit [Audience] in
public lemma discount (hx : x ∈ U i) (ht : t ∈ hearing) : ‖stress k i j x t‖ ≤ cap 801.8 := by
  refine (tardy j hx).price ht (plate k _ hx (hear_late ht).1)
    ((push (ready _).unit _).trans ?_)
  change ‖(Long.clip _ _ _ 14).F t‖ ≤ _
  rw [Short.sync_F _ hx 14 ht]
  exact (Short.cost _ hx _ _ (Short.suffix_play ht)).trans (by trop)

/-! ## Spatial and temporal discs -/

omit [Material.Farm] [LaunchLabels.Address] [WindingPlacement.Interlude] [Screen]
  [FinalInsertion.Collars] [Lights] [Commissioned] [FarApart] [GridOK] [BufferedCylinder.Dates]
  [FinalInsertion.Haul.Shipper] [Audience] [FinalInsertion.StationLaw] [Notice] [FinalInsertion.Room]
  [FinalInsertion.Opened] [FinalInsertion.Location] [FinalInsertion.Stage] [FinalInsertion.Gates]
  [FinalInsertion.Marker] [Apt.Recipe] [Apt.Broadcast] [Apt.Casting] [BatteryTheory] [FamilyTheory] in
lemma axes {x : 𝓡 → AsymptoticVector3} {w : 𝓡 → 𝓡}
    (d : Disc (fun z => terminalF i j (x z) (w z))) :
    Disc (fun z => tipTri i j (x z) (w z)) :=
  GramTriple.disc_push (.const _) d

omit [BatteryTheory] [Audience] in
lemma spatial {v : AsymptoticVector3} (hx : x ∈ U i) (hv : v ∈ roads) {m : View IndexPos}
    (g : m.Guided (focus i) (state i)) (dom : base i ⊆ m.dom)
    (h : Plot.Tests ⟨i, j, x, hx, v, hv⟩ m.toSpan) (ht : t ∈ stage) (hm : t ∈ m.I) :
    Disc (fun z => stress k i j (x + z • v) t) := by
  obtain ⟨r, e, rfl⟩ := encoded j
  let l : Plot.Line := ⟨i, decode r, x, hx, v, hv⟩
  have b := ray g (fun z => (r, Plot.y l z)) (fun _ hz => dom ⟨e, Plot.stays l hz.le⟩)
    (Plot.discFocus l)
    (fun _ hz => (Plot.time l hz.le).trans (Plot.time l (by simp)).symm)
    (fun _ hz => Plot.clear l hz) h.state h.close (k := k) hm
  exact disk_tensor (fun _ hz => plate k _ (Plot.stays l hz.le) ht)
    b.clip b.point (h.state _ hm) b.axis (axes _ (h.frame _ hm))

omit [Params] [BufferedCylinder.Day] [Hall] [Cadence.Act] [Encore] [Material.Farm]
  [LaunchLabels.Address] [WindingPlacement.Interlude] [FinalInsertion.InsertionBounds] [Screen]
  [Switch] [Kit] [Releases] [FinalInsertion.Collars] [Lights] [Commissioned]
  [FarApart] [GridOK] [BufferedCylinder.Dates] [FinalInsertion.Haul.Shipper] [Audience]
  [FinalInsertion.StationLaw] [Notice] [FinalInsertion.Room] [FinalInsertion.Opened]
  [FinalInsertion.Location] [FinalInsertion.Stage] [FinalInsertion.Gates] [FinalInsertion.Marker]
  [Apt.Recipe] [Apt.Broadcast] [Apt.Casting] [BatteryTheory] [FamilyTheory] in
lemma wander_disc {F G δ} (h : Wander F G δ) : Disc G :=
  (h.bound.bdisc.disc.matMul (Disc.const F)).congr (fun _ _ => rel_mul h.f)

omit [Switch] [Kit] [Releases] [FinalInsertion.Collars] [Commissioned] [FarApart]
  [GridOK] [BufferedCylinder.Dates] [FinalInsertion.Haul.Shipper] [Audience]
  [FinalInsertion.StationLaw] [Notice] [FinalInsertion.Room] [FinalInsertion.Opened]
  [FinalInsertion.Location] [FinalInsertion.Stage] [FinalInsertion.Gates] [FinalInsertion.Marker]
  [Apt.Recipe] [Apt.Broadcast] [Apt.Casting] [BatteryTheory] [FamilyTheory] in
lemma stays (ht : t ∈ stage) {v z} (hv : v ∈ (scene i).width t) (hz : ‖z‖ < 1) :
    t + z * v ∈ stage :=
  ((ready i).ray t ht v hv).2 z (MovingDomain.slit_of_norm_lt hz)

omit [BatteryTheory] [Audience] in
lemma temporal (hx : x ∈ U i) (ht : t ∈ stage) {v} (hv : v ∈ (scene i).width t) :
    Disc (fun z => stress k i j x (t + z * v)) := by
  obtain ⟨r, e, rfl⟩ := encoded j
  have h := fees i
  have p : (r, x) ∈ base i := ⟨e, hx⟩
  have d := ((ahead i).packed.fare _ p t ht v hv 0).bdisc.disc
  exact disk_tensor (fun _ hz => plate k _ hx (stays ht hv hz))
    ((h.clip k).fare _ p t ht v hv 0).bdisc.disc
    (fun y => ((h.spot k).fare _ p t ht v hv y).bdisc.disc)
    d.fst d.snd.snd (axes _ (wander_disc (trace_wander hx (Long.ordinary _ hx) 14 ht hv)))

/-! ## Stored tensor -/

omit [BatteryTheory] [Audience] in
lemma ni (i) : NearlyInternalOn (fun p => stress k i (decode p.1) p.2.2 p.2.1)
    ((count CueNo).idx ×ˢ hall i) := by
  let V := (count CueNo).idx ×ˢ hall i
  have h := fees i
  have a := NearlyInternalOn.comp (h.clip k).joint (S := V)
    (.prod (.prod NearlyInternalOn.id.fst NearlyInternalOn.id.snd.snd)
      (.prod NearlyInternalOn.id.snd.fst (.const 0)))
    (fun _ p => ⟨⟨p.1, p.2.2⟩, p.2.1, trivial⟩)
  have z := NearlyInternalOn.comp (h.spot k).joint (S := V ×ˢ univ)
    (.prod (.prod NearlyInternalOn.id.fst.fst NearlyInternalOn.id.fst.snd.snd)
      (.prod NearlyInternalOn.id.fst.snd.fst NearlyInternalOn.id.snd))
    (fun _ p => ⟨⟨p.1.1, p.1.2.2⟩, p.1.2.1, trivial⟩)
  exact ni_tensor (fun _ p => valid _ p.2.2 p.2.1) a z
    (Long.store_tip i).idx.ni (Long.tri i).idx.ni

omit [Switch] [Kit] [Releases] [FinalInsertion.Collars] [Lights] [Commissioned]
  [FarApart] [GridOK] [BufferedCylinder.Dates] [FinalInsertion.Haul.Shipper] [Audience]
  [FinalInsertion.StationLaw] [Notice] [FinalInsertion.Room] [FinalInsertion.Opened]
  [FinalInsertion.Location] [FinalInsertion.Stage] [FinalInsertion.Gates] [FinalInsertion.Marker]
  [Apt.Recipe] [Apt.Broadcast] [Apt.Casting] [BatteryTheory] [FamilyTheory] in
lemma narr (i) : ∀ᶠ v in 𝓝 (0 : 𝓡), ∀ t, v ∈ (scene i).width t := by
  let d := PortEnvironment.Launch.K.dial
  have p : 0 < d.load := Real.exp_pos _
  filter_upwards [Metric.ball_mem_nhds _ (div_pos Ports.horizon_pos p)] with v hv t
  rw [Metric.mem_ball, dist_zero_right] at hv
  exact .inl (hv.trans_le (div_le_div_of_nonneg_right (le_max_right _ _) p.le))

omit [BatteryTheory] in
public lemma store (i) : Archive i (stress k i) := by
  have : CompleteSpace AsymptoticMatrix3 := ModelVectorSpace.complete
  obtain ⟨T, u, a⟩ := eventually_iff_exists_mem.mp (narr i)
  obtain ⟨X, v, b⟩ := eventually_iff_exists_mem.mp (Plot.tight i)
  have r : DiscRegion 𝓡 (hall i) (T ×ˢ X) :=
    ⟨prod_mem_nhds u v, fun _ _ hp hd _ hz =>
      let ⟨hv, _⟩ := b _ hd.2
      ⟨stays hp.1 (a _ hd.1 _) hz, roads_stay hp.2 hv hz.le⟩⟩
  apply Store.of_discMap r (ni k i) (A := cap 812.3)
  rintro j ⟨t, x⟩ ⟨ht, hx⟩ ⟨d, y⟩ ⟨hd, hy⟩
  obtain ⟨hv, g⟩ := b y hy
  have h := a d hd t
  let f (z w : 𝓡) := stress k i j (x + z • y) (t + w * d)
  have c {z w} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) : ‖f z w‖ ≤ cap 812.3 :=
    price k j (roads_stay hx hv hz.le) (stays ht h hw)
  apply BDisc.diag (g := f)
  · intro w hw
    have m := stays ht h hw
    exact ⟨spatial k j hx hv (ahead i) Subset.rfl (g j x hx) m m _, fun hz => c hz hw⟩
  · exact fun _ hz => ⟨temporal k j (roads_stay hx hv hz.le) ht h _, c hz⟩

/-! ## Terminal tensor API -/

omit [BatteryTheory] in
public lemma disc (hx : x ∈ U i) {v} (hv : v ∈ roads) (ht : t ∈ hearing) :
    Disc (fun z => stress k i j (x + z • v) t) :=
  spatial k j hx hv (rear i) Subset.rfl (Plot.suffix_tests _) (hear_late ht).1 ht

omit [BatteryTheory] [Audience] in
public lemma plane [VelocityTheory] (hx : x ∈ U i) (ht : t ∈ hearing) :
    (stress k i j x t)ᵀ = stress k i j x t ∧ stress k i j x t *ᵥ (tipTri i j x t).d = 0 :=
  (plate k j hx (hear_late ht).1).plane

omit [Material.Farm] [LaunchLabels.Address] [WindingPlacement.Interlude] [Screen]
  [FinalInsertion.Collars] [Lights] [Commissioned] [FarApart] [GridOK] [BufferedCylinder.Dates]
  [FinalInsertion.Haul.Shipper] [Audience] [FinalInsertion.StationLaw] [Notice] [FinalInsertion.Room]
  [FinalInsertion.Opened] [FinalInsertion.Location] [FinalInsertion.Stage] [FinalInsertion.Gates]
  [FinalInsertion.Marker] [Apt.Recipe] [Apt.Broadcast] [Apt.Casting] [BatteryTheory] [FamilyTheory] in
public lemma halves (g : stress k i j x t ≠ 0) : listens (aim i j x).time k t :=
  clip_support (fun e => g (by rw [stress, Apt.tensor, e, zero_smul]))

omit [BatteryTheory] [Audience] in
public lemma pairing [VelocityTheory] [Terminal] [Listening]
    (hx : x ∈ U i) (m) (tr : ∀ t ∈ hearing, Matrix.trace (m t) = 0) :
    Stroke.pair afterAt finish m (stress k i j x) =
      hear (aim i j x) afterAt finish (tip i j x) k (fun t => (tipTri i j x t).dshape (m t)) := by
  rw [Listening.reads]
  exact intervalIntegral_congr fun t ht =>
    let th := (uIcc_of_le gate_lt.le).subset ht
    (plate k j hx (hear_late th).1).read _ (tr _ th)

end Quote

end Loom
end PressureFeedback.ShearAmplifier

end

end OAI.MathematicalPhysics.NavierStokes
