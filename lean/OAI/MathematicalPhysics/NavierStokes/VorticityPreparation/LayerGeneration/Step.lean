module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Showing.Heat
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Summit
import OAI.Analysis.IncompressibleFlow.Vorticity.Basic
import OAI.Analysis.IncompressibleFlow.VolumePreserving.Divergence
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Layout.VenueForConstruction
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Unroll
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.RiggingBasic
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Lower.SharpGeometryFromWarpBounds

/-!
# Through the preparation layer

Using the real deployment (needle):
* `book` sets up the **real** preparation program (via Ascent).
* `attend` sets up the **Col** stove, as in View.

Heat provided ticket and stove geometry; here we track how placement,
ambient field, domains and depth clock match across scales through
the needle interval. In particular this connects to the
`Seats` interface in III viscous preparation.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

/-! ## Clearance and ambient field of a plan -/

namespace VorticityPreparation.LayerGeneration.Showing

open Set Metric VortexLayer VortexWinding Function ChamberPackets.Entry
open scoped FastVector ContDiff

/-- One deployment through the replay interval including booth data. -/
structure Rows (P : Plan) (m : Motion) (n : Needle) : Prop where
  valid : n.Valid
  rel : n.Relates m P
  plan : P.OK n.p

namespace Rows
variable {P : Plan} {m : Motion} {n : Needle} (h : Rows P m n)
include h

lemma L_pos : 0 < n.L :=
  (mul_pos (by norm_num) h.valid.aperture.supp).trans_le h.valid.aperture.length

lemma fits : n.booth.W < n.L / 2 := by
  payfund [h.valid.aperture.supp, h.valid.aperture.length]

lemma seed : 0 < n.R0 := by payfund [h.valid.split.2]

lemma shape : Layout.Shape n.T := by
  obtain ⟨_, _, w⟩ := h.valid.ward
  exact .of_ward w h.seed (show 0 < n.d0 by payfund [h.valid.place.2]) rfl

lemma periodic : ZPer n.T.per (fun x => x ∈ n.T.core) := by
  obtain ⟨_, _, w⟩ := h.valid.ward
  intro x
  simp only [Flat.mem_core]
  change (0.99 ≤ n.w.warm (n.T.model _)) = (0.99 ≤ n.w.warm (n.T.model x))
  rw [h.shape.model_zper, w.warm_shift]

lemma frame : P.deep = Icc n.s n.f := by rw [Plan.deep, h.rel.s, h.rel.f]

lemma H {t} (ht : t ∈ P.deep) : P.H t = periodize n.L (n.M.velocity t) := by
  rw [h.frame] at ht
  simp only [h.rel.H, h.rel.event.velocity_right n.M ht.1]

lemma H_per {t} (ht : t ∈ P.deep) :
    P.H t = (n.M.per n.L).velocity t := by
  rw [h.H ht, h.valid.event.supp.velocity_per h.L_pos h.fits]

lemma ambient {t} (ht : t ∈ P.deep) {x} (hx : ‖x‖ < n.L / 2) :
    P.H t x = n.M.velocity t x := by
  rw [h.H_per ht]
  exact h.valid.event.supp.velocity_per_apply h.L_pos h.fits _
    (ball_subset_perBox _ (by simpa))

lemma reg : CxPer ∞ n.L P.H P.deep :=
  .congr
    ⟨cxOn_of_contDiff (n.M.per n.L).smooth_velocity,
     fun _ _ => (h.valid.event.supp.periodization h.L_pos h.fits).per.velocity _⟩
    (fun _ => h.H_per)

lemma clear : Clear n.p P where
  ok := h.plan
  period := by
    rw [h.rel.L]
    payfund [h.valid.aperture.support, h.valid.aperture.length]
  period_le := by rw [h.rel.L]; exact h.valid.upper.trans (by payfund [])
  core_per := by rw [h.rel.per, h.rel.core]; exact h.periodic
  chart_per := by
    rw [h.rel.per]
    change (n.R0 ^ 2)⁻¹ ≤ _
    payfund [h.seed, h.valid.split.2]
  width := by
    intro x hx
    have hd := h.plan.sub hx
    rw [h.rel.dom] at hd
    refine (h.shape.dom_width hd).trans ?_
    change n.R0 * n.d0 ^ (1.5 : ℝ) * 12 ≤ _
    payfund [h.seed, h.valid.split.1, h.valid.place.1, h.valid.place.2]
  reg := by rw [h.rel.L]; exact h.reg.cxRPer h.L_pos isCompact_Icc
  div := by
    intro t ht
    rw [h.H_per ht, Motion.coordDivergence_velocity]
  jet := by
    intro t ht k
    rw [h.H ht]
    have le : n.booth.P ≤ n.p.loose := by payfund [h.valid.aperture.cost]
    intro x hx
    have j := n.jet_per h.L_pos h.fits k t h.valid.event x hx
    exact (j.shrink (by payfund [le, h.valid.aperture.cost])).weaken le

lemma upper (t) : n.R t ≤ n.p.keel * n.p.Rs :=
  (h.valid.drop.range t).2.trans h.valid.begin_depth.1

lemma bound (t) : ‖n.R t‖ ≤ n.p.loose := by
  rw [Real.norm_of_nonneg (h.valid.drop.pos trivial).le]
  exact (h.upper t).trans (by payfund [])

lemma lip (x y) : ‖n.R x - n.R y‖ ≤ n.p.loose * ‖x - y‖ := by
  refine (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => h.valid.drop.diff t) ?_ trivial trivial
  intro t _
  exact (h.valid.drop.rate t trivial).trans (by payfund [h.upper t])

end Rows
end VorticityPreparation.LayerGeneration.Showing

/-! ## Through correspondence with the stove -/

namespace VorticityPreparation.LayerGeneration.Showing

open Analysis.AsymptoticField Set LaunchLabels WindingPlacement Cadence BufferedCylinder LaunchDepth
open Ticket
open scoped FastCol FastVector Matrix Matrix.Norms.Elementwise

open ChamberPackets.Entry Screening Premiere

variable [Scale] [p : Params] [Cache] [LayerGeneration.Venue] [LaunchDepth.Screening] [Premiere]
variable [Cache.Pins] [LayerGeneration.Venue.Ap]
  [Admitted] [LayerGeneration.Premiere.OK] [Separated p]

omit [Premiere] [LayerGeneration.Premiere.OK] in
lemma valid : Ev i, (n i).Valid := by
  filter_upwards [Admitted.ok,
    LayerGeneration.Venue.Ap.aperture, LayerGeneration.Venue.Ap.optical,
    LayerGeneration.Venue.Ap.length, Cache.Pins.has] with i ok ap opt len pin
  refine ⟨ok, ?_, ?_, ?_⟩
  · rwa [Admitted.p, Admitted.booth]
  · rwa [Admitted.p, Admitted.booth]
  · rw [Needle.L, Admitted.booth,
      Admitted.p, len, pin.at_110000]
    exact scalePower_mono (b := p.S 211) (by separate) i

lemma rows : Ev i, Rows (program i) (Premiere.intro i) (n i) := by
  filter_upwards [valid, LayerGeneration.Premiere.OK.relates,
    LayerGeneration.Premiere.OK.ready] with i v r g
  exact ⟨v, r, by rw [Admitted.p]; exact g.toOK⟩

variable {u : RepresentativeSequence ℝ} {t : 𝓡}

/-- Descend the needle dial (a falling schedule). -/
def counter (t : 𝓡) : 𝓡 :=
  DCol.lift (fun i => (n i).R (reprSeq t i))

lemma exact_count (h : Represents u t) :
    Represents (fun i => (n i).R (u i)) (counter t) := by
  have cheap : PolyGrowth (fun i => (n i).p.loose) := by
    simp_rw [Admitted.p]
    exact (polyGrowth_scalePower _).congr (Cache.Pins.has.mono fun _ hp => hp.at_270000.symm)
  refine (DCol.represents_lift (cheap.mono ?_)).congr_rapid ?_
  · exact rows.mono fun _ g => (g.bound _).trans (le_abs_self _)
  · refine ((h.eq_iff (represents_reprSeq t)).mp rfl).mul_bound cheap ?_
    exact rows.mono fun _ g => (g.lip _ _).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_abs_self _) (norm_nonneg _))

lemma depth (h : Through program u t) :
    Represents (fun i => (program i).R (u i)) (counter t) := by
  refine (exact_count h.rep).congr ?_
  filter_upwards [rows, h.mem] with i g hi
  rw [g.frame] at hi
  exact (g.rel.depth hi).symm

lemma frame (h : Through program u t) : InFrame u := by
  filter_upwards [rows, h.mem] with i g hi
  rwa [← g.frame]

variable [Day] [Hall] [Cadence.Act] [Cadence.Encore] [Roster] [Cabinet] [Dubbing]

omit [Premiere] [Cache.Pins] [LayerGeneration.Venue.Ap] [LayerGeneration.Premiere.OK] [Separated p] in
lemma in_frame (ht : t ∈ Icc Cadence.t2.launch (Cadence.t2.gate Cadence.nodeF)) :
    ∃ u, InFrame u ∧ Represents u t := by
  exact Dubbing.s.hit_Icc Dubbing.f
    (Admitted.ok.mono fun _ h => h.event.order) ht

lemma ambient {Y y} (ht : Through program u t) (h : VRep Y y) (hy : ‖y‖ ≤ 1) :
    VRep (fun i => (program i).H (u i) (Y i)) (VJet.ceval (Cadence.t2.whole.cmd t) y) := by
  refine (Dubbing.velocity (frame ht) ht.rep h hy).congr ?_
  have b : Y ≼ scalePower 0 := h.norm_le_exp_iff.mp (by simpa)
  filter_upwards [rows, ht.mem, Cache.Pins.has,
    b.lt_scalePower (show 0 < p.S 235 by separate)] with i g m pin a
  refine (g.ambient m (lt_of_lt_of_le a ?_)).symm
  rw [← g.rel.L]
  have h := pin.at_70000
  change (Cache.p i).seat = scalePower _ i at h
  rw [← h, ← Admitted.p]
  payfund [g.clear.period]

variable [WindingPlacement.PlanOK] [Stocked]
variable [Address] [AddressOK] [WindingPlacement.Ready₂] [Ticket] [Issued]
variable {X : RepresentativeSequence R3} {x : AsymptoticVector3}

section
omit [Cache] [LayerGeneration.Venue] [Premiere] [Cache.Pins] [LayerGeneration.Venue.Ap]
  [Admitted] [LayerGeneration.Premiere.OK] [Separated p]

/-! Agreement on domains via the warm mask. -/

lemma heat_represents (h : VRep X x) :
    Represents (fun i => (n i).T.warm
      ((n i).T.model (X i))) (heat x) := by
  refine (Stocked.valid.warm_represents (model_rep h)).congr ?_
  filter_upwards with i
  rw [← Dubbing.ward]
  rfl

lemma bound_dom (h : VRep X x) (hx : x ∈ stoveDom) :
    Ev i, X i ∈ (n i).T.dom :=
  Represents.zero.lt (heat_represents h) (lt_trans (by norm_num : (0 : 𝓡) < 0.5) hx)

-- Circular placement after accounting for the convention on axes.
lemma cyclic (h : VRep X x) (hx : x ∈ stoveDom) :
    VRep (fun i => cyc3 ((n i).T.place (X i))) (paint x) := by
  refine ((Asymptotic.Wind.Lower.circum (model_rep h) (rim_dom hx)).smul Dubbing.d0).congr ?_
  filter_upwards with i
  simp only [Flat.place, VortexWinding.circZ, map_smul]
  rfl

end

variable {P : Asymptotic.Wind.Play}

-- Chart agreement via stack match starting at this point.
lemma chart (a : SplitAnchored P) (ht : Through program u t) (h : VRep X x) (hx : x ∈ stoveDom) :
    VRep (fun i => (program i).T.F (u i) (X i)) (P.f t (paint x)) := by
  rw [a.f]
  refine (Dubbing.stack (frame ht) ht.rep (cyclic h hx)).congr ?_
  filter_upwards [rows, ht.mem, bound_dom h hx] with i g m k
  rw [g.frame] at m
  exact (g.rel.replay _ m k).symm

lemma seats [Cadence.GridOK] (a : SplitAnchored P) : Seats Cache.p program (stove P counter) := by
  have lim : Represents (fun _ => 0.99) (0.99 : 𝓡) := Represents.ofScientific ..
  exact {
    clear := rows.mono fun _ g => Admitted.p _ ▸ g.clear
    stove := stove_ok _
    s := Dubbing.s.congr (rows.mono fun _ g => g.rel.s.symm)
    f := Dubbing.f.congr (rows.mono fun _ g => g.rel.f.symm)
    depth := depth
    core := by
      intro X x h hx
      filter_upwards [rows, lim.lt (heat_represents h)
        (lt_trans (by norm_num : (0.99 : 𝓡) < 0.995) hx)]
        with i g hi
      rw [g.rel.core, Flat.mem_core]; exact hi.le
    aperture := by
      intro X x h hx
      refine lt_of_lt_of_le (by norm_num) (lim.le (heat_represents h) ?_)
      filter_upwards [rows, hx] with i g hi
      rw [g.rel.core, Flat.mem_core] at hi; exact hi
    dom := by
      intro X x h hx; filter_upwards [rows, bound_dom h hx] with i g k
      rwa [g.rel.dom]
    chart := chart a
    ambient := ambient
  }

end VorticityPreparation.LayerGeneration.Showing

end

/-! ## Application -/

@[expose] public noncomputable section

namespace VorticityPreparation.LayerGeneration

open Analysis.AsymptoticField LaunchDepth

theorem book :
    WStep (Screening.Admitted LayerGeneration.Venue.Ap Cache.Pins Summit)
      (Premiere : LayerGeneration.Premiere.OK) := by
  filter_upwards [eventually_isSeparated] with p sp
  intros
  have h : Ev i, ∃ pre P, (Screening.n i).Relates pre P ∧ P.Ready (Cache.p i) 500 := by
    filter_upwards [Showing.valid, Summit.reaches] with i v summit
    exact summit.prepare _ (Screening.Admitted.p i) v
  simp only [holds_exists, holds_and] at h
  obtain ⟨pre, P, h₁, h₂⟩ := h
  let pr : Premiere := ⟨P, pre⟩
  exact ⟨pr, h₂, h₁⟩

open LaunchLabels WindingPlacement Cadence

open Showing

theorem attend :
    WStep (Stocked Cadence.GridOK Cadence.Routes Cache.Pins LayerGeneration.Venue.Ap
      Screening.Admitted Screening.Dubbing LayerGeneration.Premiere.OK
      AddressOK WindingPlacement.PlanOK WindingPlacement.Ready₂)
      (Ticket Ticket.Seat Ticket.Align View View.Booked : View.Scene) := by
  filter_upwards [eventually_isSeparated] with p sp
  intros
  obtain ⟨t, h, raw⟩ := issue (fun i => (Screening.n i).T.w)
  obtain ⟨P, a⟩ := split_anchored
  let v : View := ⟨stove P counter⟩
  refine ⟨t, seat raw, align, v, ⟨seats a⟩, scene a counter (fun x hx => ?_)⟩
  obtain ⟨_, hu, hr⟩ := in_frame hx
  exact Screening.Dubbing.clock hu hr (exact_count hr)

end VorticityPreparation.LayerGeneration

end

end OAI.MathematicalPhysics.NavierStokes
