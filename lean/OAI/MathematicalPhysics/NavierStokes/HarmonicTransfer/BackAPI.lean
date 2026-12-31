module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Back
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Post
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TransportUniquenessOnStrip
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LaneTrack
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.AxisymmetricTransportTypes
public import OAI.Combinatorics.Fin.SmallCardinal
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PackPlay
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Sync
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Packets
import OAI.Analysis.AsymptoticField.AnalyticDisc.Family
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Back-frame assembly via scalar transport

See also Paper II A15 (Jacobian and Jacobi calculations). On the
motion of a released strip, or more generally under the same scalar
inversion and coarsest velocity conditions, we can follow material
labels in strip classes. We initialize them to those of the bed,
where they have invertible Jacobian; the inverse-volume equation
then ensures this persists.

See `Service.exists_back` below.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Combinatorics.Fin
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField
open scoped FastPack

@[expose] public section

variable [Scale] [AxisymmetricTransport]

/-- Reference frame of the quiet sheet. -/
def AxisymmetricTransport.back (b : Block) (i : Strip) : Motion.Back :=
  (![Packet.playQ (AxisymmetricTransport.shift b i), 0, 0],
    Packet.playQ (Ring.inverse (1 + Packet.dz (AxisymmetricTransport.shift b i))))

namespace Motion.Back

variable (b : Block) (i : Strip) (w : Width) (t : Track)

abbrev radius : ℝ := Real.exp 1e31

/-- Frame solved on a released strip, synchronized with the bed at startup. -/
structure Complete (h : Back) (l : Motion) : Prop extends h.Good l where
  fit_B (j) : TrackFit w t (h.B j) radius
  fit_d : TrackFit w t h.d radius
  sil_B (j) : TrigonometricField.Silent (h.B j - (AxisymmetricTransport.back b i).B j)
  sil_d : TrigonometricField.Silent (h.d - (AxisymmetricTransport.back b i).d)

structure Service (S : Set Motion) (F : Motion → Back) : Prop where
  rig : w = .wide → RigOn F S
  complete : ∀ l ∈ S, Complete b i w t (F l) l

end Motion.Back

variable [Challenge] [Vacuum] [Birth]

theorem Post.Weld.cruise {b i p w l} (h : Post.Weld p b i w l) : Motion.Cruise l :=
  ⟨h.u.real, h.v.real, h.w_fit.real, h.collar⟩

end

namespace Motion.Back

variable [Scale]

-- To construct a moving frame, once we have an inverse determinant
-- we get its equation automatically.
lemma good_of_inverse {l : Motion} {h : Back}
    (ho : ∀ j, l.D (h.B j) = -l.vel j)
    (hd : h.d * h.jac.det = 1) : Good h l := by
  refine ⟨⟨ho, ?_⟩, hd⟩
  have hi := congrArg l.D hd
  rw [D_mul, D_one, D_det ho, mul_left_comm h.d, hd, mul_one, ← sub_eq_add_neg,
    sub_eq_zero] at hi
  rw [← hi, mul_assoc, mul_comm h.jac.det, hd, mul_one]

section

-- Quiet reference frame.
variable [AxisymmetricTransport]

open Packet

def calm (b : Block) (i : Strip) : Motion :=
  ((playQ (AxisymmetricTransport.u b i), 0), 0, 0)

variable (b : Block) (i : Strip)

lemma back_det :
    (AxisymmetricTransport.back b i).jac.det = playQ (1 + dz (AxisymmetricTransport.shift b i)) := by
  rw [map_add, playQ_dz]
  have hone : playQ 1 = 1 := deckQ.play_one
  simp [Matrix.det_fin_three, jac, B, AxisymmetricTransport.back, pde, hone]
  rfl

variable [BedEst]

lemma near : ‖1 + dz (AxisymmetricTransport.shift b i) - 1‖ < 1 := by
  rw [add_sub_cancel_left]
  exact (BedEst.norm_dz_shift b i).trans_lt (by tfast)

lemma back_good : Good (AxisymmetricTransport.back b i) (calm b i) := by
  apply good_of_inverse
  · intro j
    cases j using cases_fin_three
    · change (calm b i).D _ = -playQ (AxisymmetricTransport.u b i)
      simp only [D, calm, u, v, w, zero_mul, add_zero]
      change TrigonometricField.dt (playQ _) + playQ _ * TrigonometricField.dz (playQ _) = _
      rw [← playQ_dt, ← playQ_dz]
      have play_mul : ∀ f g, playQ (f * g) = playQ f * playQ g := deckQ.play_mul
      rw [← play_mul, ← map_add, BedEst.shift_eq, map_neg]
    all_goals exact show (calm b i).D 0 = -0 by rw [D_zero, neg_zero]
  · rw [back_det]
    change deckQ.play (Ring.inverse _) * deckQ.play _ = _
    rw [← Deck.play_mul, Ring.inverse_mul_cancel _ (near_unit (near b i)), Deck.play_one]

variable {b i} {w : Width} {t : Track}

lemma back_B (j) : TrackFit w t ((AxisymmetricTransport.back b i).B j) laneRadius := by
  cases j using cases_fin_three
  · exact (BedEst.base_shift b i).fit_of_le ((BedEst.norm_shift ..).trans (by tfast))
  all_goals exact TrackFit.zero.mono (by tfast)

lemma back_d : TrackFit w t (AxisymmetricTransport.back b i).d laneRadius :=
  (BaseQ.one.add (BedEst.base_shift b i).dz |>.inverse (near ..)).fit_of_le
    ((norm_inverse_le (near ..)).trans (by tfast))

end

variable {l : Motion} {w : Width} {t : Track} {b : Block} {i : Strip}

local notation:50 x " ≋ " y:51 => TrigonometricField.Sync (Set.ofPred Early) (x : PhysQ) (y : PhysQ)

lemma silent {f g} : TrigonometricField.Silent (f - g) ↔ f ≋ g :=
  ⟨fun h x hx _ he => sub_eq_zero.mp (h x hx he),
    fun h x hx he => sub_eq_zero.mpr (h x hx hx he)⟩

-- Persistence of the inverse determinant.
lemma persist (hl : Cruise l)
    {h h₀ : Back} (hh : h.Moves l) (hd : h₀.d * h₀.jac.det = 1)
    (hB : ∀ j, h.B j ≋ h₀.B j) (hd' : h.d ≋ h₀.d) : Good h l := by
  constructor
  · exact hh
  have cell (j k) : h.jac j k ≋ h₀.jac j k :=
    TrigonometricField.Sync.refl.add ((hB j).pd isOpen_early _)
  have sync : h.d * h.jac.det ≋ 1 := by
    rw [← hd]
    apply hd'.mul
    intro x hx _ he
    change TrigonometricField.ev x h.jac.det = TrigonometricField.ev x h₀.jac.det
    rw [RingHom.map_det, RingHom.map_det]
    exact congrArg Matrix.det (Matrix.ext fun j k => cell j k x hx hx he)
  exact sub_eq_zero.mp (hl.eq_zero (by rw [D_sub, hh.invariant, D_one, sub_self])
    fun x hx ex => silent.mpr sync x hx (ex.symm ▸ early_start))

variable {S : Set Motion}

lemma rig_vel (j) : RigOn (fun l => vel l j) S :=
  fun _ d _ => (disc_vel d).apply j

lemma rig_op (spin) (f : PhysQ) : RigOn (fun l => op l spin f) S :=
  fun _ d _ => disc_op spin d (.const f)

variable [AxisymmetricTransport]

structure Suitable (b : Block) (i : Strip) (w : Width) (t : Track) (l : Motion) : Prop where
  cruise : l.Cruise
  fit_vel (j) : TrackFit w t (l.vel j) laneRadius
  sync_vel (j) : l.vel j ≋ (calm b i).vel j

namespace Suitable

lemma sync_op (hl : Suitable b i w t l) (spin f) :
    op l spin f ≋ op (calm b i) spin f := by
  have U : l.u ≋ (calm b i).u := hl.sync_vel 0
  have V : l.v ≋ (calm b i).v := hl.sync_vel 1
  have W : l.w ≋ (calm b i).w := hl.sync_vel 2
  apply TrigonometricField.Sync.sub
  · exact ((TrigonometricField.Sync.refl.add (U.mul .refl)).add (V.mul .refl)).add (W.mul .refl)
  · split
    · exact ((U.dz.add (V.pd isOpen_early _)).add
        (W.pd isOpen_early _)).mul .refl
    · exact .refl

lemma fit_op (hl : Suitable b i w t l) (spin) {f}
    (hf : TrackFit w t f laneRadius) :
    TrackFit w t (op l spin f) (Real.exp 3e30) := by
  have U : TrackFit w t l.u laneRadius := hl.fit_vel 0
  have V : TrackFit w t l.v laneRadius := hl.fit_vel 1
  have W : TrackFit w t l.w laneRadius := hl.fit_vel 2
  apply TrackFit.sub_same
  · exact (((hf.dt.add (U.mul hf.dz)).add (V.mul hf.da)).add
      (W.mul hf.dq)).mono (by tfast)
  · split
    · exact (((U.dz.add V.da).add W.dq).mul hf).mono (by tfast)
    · exact TrackFit.zero.mono (by tfast)

end Suitable

/-- Extend a scalar equation, given its solution on the quiet motion. -/
lemma extend (hs : Saddle w t S) (h : ∀ l ∈ S, Suitable b i w t l)
    (spin : Bool) {G : Motion → PhysQ} (hr : RigOn G S)
    (hg : ∀ l ∈ S, TrackFit w t (G l) laneRadius)
    (hc : ∀ l ∈ S, G l ≋ G (calm b i))
    {f : PhysQ} (hf : TrackFit w t f laneRadius)
    (he : op (calm b i) spin f = G (calm b i)) :
    ∃ F, (w = .wide → RigOn F S) ∧
      ∀ l ∈ S, op l spin (F l) = G l ∧ TrackFit w t (F l) radius ∧ F l ≋ f := by
  let H l := G l - op l spin f
  have ticket (l) (hl : l ∈ S) : H l ∈ Ticket w t (Real.exp 3e30) :=
    ⟨((hg l hl).mono (by tfast)).sub_same ((h l hl).fit_op _ hf),
      silent.mpr (((hc l hl).right (.of_eq he.symm)).right ((h l hl).sync_op spin f).symm)⟩
  obtain ⟨sol, hsol⟩ := hs spin
  obtain ⟨use, rig⟩ := hsol (Real.exp 3e30)
  refine ⟨fun l => sol (l, H l) + f, fun hw => ?_, fun l hl => ?_⟩
  · exact ((rig hw).comp (.prodMk .id (hr.sub (rig_op spin f))) fun l hl =>
      ⟨hl, ticket l hl⟩).add (.const f)
  · obtain ⟨eqn, fit, sil⟩ := use _ hl _ (ticket l hl)
    exact ⟨by rw [op_add, eqn, sub_add_cancel], (fit.add hf).mono (by tfast),
      silent.mp (by rwa [add_sub_cancel_right])⟩

variable [BedEst]

lemma solve (hs : Saddle w t S) (h : ∀ l ∈ S, Suitable b i w t l) :
    ∃ F, Service b i w t S F := by
  have quiet := back_good b i
  choose F Fr Fh using fun j =>
    extend hs h false (rig_vel j).neg (fun l hl => ((h l hl).fit_vel j).neg)
      (fun l hl => ((h l hl).sync_vel j).neg) (back_B (b := b) (i := i) j)
      (by simpa only [op, Bool.false_eq_true, ↓reduceIte, sub_zero] using quiet.offset j)
  obtain ⟨G, Gr, Gh⟩ :=
    extend hs h true (.const 0) (fun _ _ => TrackFit.zero.mono (by tfast))
      (fun _ _ => .refl) (back_d (b := b) (i := i)) (sub_eq_zero.mpr quiet.volume)
  let H (l) : Back := (fun j => F j l, G l)
  refine ⟨H, fun hw => (RigOn.pi fun j => Fr j hw).prodMk (Gr hw), ?_⟩
  intro l hl
  have hm : (H l).Moves l := by
    refine ⟨fun j => ?_, sub_eq_zero.mp (Gh l hl).1⟩
    simpa only [op, Bool.false_eq_true, ↓reduceIte, sub_zero] using (Fh j l hl).1
  exact ⟨persist (h l hl).cruise hm quiet.det (fun j => (Fh j l hl).2.2) (Gh l hl).2.2,
    fun j => (Fh j l hl).2.1, (Gh l hl).2.1,
    fun j => silent.mpr (Fh j l hl).2.2, silent.mpr (Gh l hl).2.2⟩

end Motion.Back

variable [Scale] [AxisymmetricTransport] [Challenge] [Vacuum] [Birth] [SceneRule]

/-- Back frames assembled for a release solver. -/
public theorem Service.exists_back [BedEst] {b i f}
    (h : Service b i f) (w : World) :
    ∃ F, Motion.Back.Service b i w.width (track b i)
      ((fun p => f p w) '' Post.box b i) F := by
  apply Motion.Back.solve (h.saddle w)
  rintro _ ⟨p, hp, rfl⟩
  have g := h.weld p hp w
  exact ⟨g.cruise, cases_fin_three g.u g.v g.w_fit, cases_fin_three (Motion.Back.silent.mp g.sil_u)
    (fun x hx _ => g.sil_v x hx) (fun x hx _ => g.sil_w x hx)⟩

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
