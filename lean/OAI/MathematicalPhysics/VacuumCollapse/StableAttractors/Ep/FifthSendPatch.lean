module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendPatchSpec
-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendPrinters
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.SendAlbum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentEdgeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamOKAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Board
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamEventAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamReach
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneProbeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice

-- end internal

/-!
# Printing patch and individual spots

This proves `patchKit` and `dabKit`: on the printing patch, label/phase laws;
and the timing geometry of Send.2–3.

First identify the print interaction and coordinates over a patch.
For the finer schedule geometry, we apply intersection and transversality
from `EdgeKit`. Intersection controls displacement to two spot centers;
if distinct, their relative timing bars the interaction.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Fifth

-- begin internal

namespace Dab
open scoped Price

open Filter
open scoped Accelerate

variable [Epoch]

class Ready : Prop extends BeamOK, Printers, EdgeKit, Photo

omit [Epoch] in
lemma ready : Usually Ready := by
  filter_upwards [beamOK, printers, edgeKit, probeGeometry] with e b p g h
  exact {}

variable [Ready]
local macro "pay" : tactic => `(tactic| (have : Ladder := inferInstance; price only))

lemma from_lip (p : ℋ Bool) (n : ℋ ℤ) {x y : ℋ (X 4)} {d : ℝ}
    (h : K.Bd d (y - x)) : K.Bd d (fromPrint p n y - fromPrint p n x) :=
  (h.wander_lip fun u _ => Photo.from_reg p n u).mono (by pay)

lemma loc (p : ℋ Bool) (n : ℋ ℤ) :
    Ev ((Cell.print p n).loc = fromPrint p n 0) := by
  evt [Photo.data] with h
  change event (.print p) n = _
  rw [event_print, ← h.from_shift, zero_add]

lemma close (p : ℋ Bool) (n : ℋ ℤ) {x : ℋ (X 4)} {d : ℝ}
    (hx : K.Bd d x) :
    K.Bd d (fromPrint p n x - (Cell.print p n).loc) := by
  apply (from_lip p n (x := 0) (y := x) (by simpa only [sub_zero])).congr
  evt [loc p n] with h
  rw [h]

variable {f : ℋ Fibre} {p : ℋ Bool} {x : ℋ (X 4)}

lemma has (hf : Ev (f ∈ fibres)) (hp : Ev (f.sender = p)) (n : ℋ ℤ) :
    Ev ((Cell.print p n).Has f.port) := by
  evt [hp, fibre_prints hf] with hp pr
  rw [hp] at pr
  exact ⟨Board.at_print.mpr pr, .inl rfl⟩

lemma tube (hf : Ev (f ∈ fibres)) (n : ℋ ℤ) :
    Ev ((Cell.print p n).tube f.port = duct f.port n) := by
  evt [fibre_prints hf] with pr
  unfold Cell.tube Cell.birthEp
  rw [Board.shift_of_print pr.2, sub_zero, ite_self]
  rfl

lemma view (hf : Ev (f ∈ fibres)) (hp : Ev (f.sender = p)) (n : ℋ ℤ)
    (hx : K.Bd (-0.8 * l) x) :
    (Cell.view (Cell.print p n)).has (fromPrint p n x) :=
  let h := has hf hp n
  (Cell.contact_near (Ev.all rfl) h (by pay) (close p n hx)).view h

lemma edge (hf : Ev (f ∈ fibres)) (hx : K.Bd (-0.8 * l) x) : SightEdge f x :=
  EdgeKit.wide hf (hx.mono (by pay))

lemma patchKit : PatchKit where
  law {f} hf n := by
    let c : ℋ Cell := Cell.print f.sender n
    have ok : Ev c.Ok := Ev.all (Cell.print_ok _ _)
    have hp : Ev (f.sender = f.sender) := Ev.all rfl
    have h := has hf hp n
    have input : Ev (f.gate ∈ c.inputs) := by
      evt [cellNet, h] with net h
      exact h.slot
    have labels {x : ℋ (X 4)} (hx : K.Bd (-0.8 * l) x) :
        Ev ((c.tube f.port).labels (fromPrint f.sender n x) = printY f x) := by
      evt [tube (p := f.sender) hf n, (edge hf hx).labels n] with ht lab
      exact ht.symm ▸ lab
    have charges {x : ℋ (X 4)} (hx : K.Bd (-0.8 * l) x) :=
      SceneOK.charges ok _ (view hf hp n hx)
    have allowed {x : ℋ (X 4)} (hx : K.Bd (-0.8 * l) x) (j : ℋ ℤ) (hj : Tone j) :
        K.Allowed carrier (.harm f.port j) (fromPrint f.sender n x) := by
      apply (charges hx).harmonic.mpr
      refine ⟨h, hj, ?_, ?_⟩
      · exact ((edge hf hx).size.mono (by pay)).congr ((labels hx).mono Eq.symm)
      · apply Scale.Bd.zero.congr
        evt [(Cell.view_window (view hf hp n hx) h).during le_rfl,
          (Cell.duct_bounds h).after input] with d a
        exact (max_eq_left (by linarith only [d.1, a, Cell.cut_pos])).symm
    exact {
      ok := ok
      has := h
      input := input
      slot := Ev.all rfl
      port := by
        evt [cellNet, h] with net h
        exact h.port
      view _ := view hf hp n
      labels _ := labels
      allowed _ := allowed
      phase x hx j hj := by
        evt [(charges hx).phase (allowed hx j hj), labels hx] with h lab
        rw [← lab]
        exact h.self_of_nhds
    }

/-! ## Spot timing -/

variable {t t' : Tint} {s s' : ℋ Spot} {n : ℋ ℤ}

omit [Ready] in
lemma mem (hs : Spot.Ready t s) (b : Bool) : Ev (s.loom.beam b ∈ fibres) :=
  hs.loom.mono fun h => beam_mem_fibres.mpr h

omit [Epoch] [Ready] in
lemma sender (s : ℋ Spot) (b : Bool) : Ev ((s.loom.beam b).sender = s.loom.sender) :=
  Ev.all (Loom.sender_beam ..)

lemma coarse (hx : (Cell.view (Cell.print p n)).has x) :
    K.Bd (-0.998 * a) (x - fromPrint p n 0) := by
  apply (Cell.view_loc (Ev.all rfl) hx).congr
  evt [loc p n] with h
  rw [h]

lemma hit (hs : Spot.Ready t s) {b : Bool} {w : ℝ}
    (h : InDab w (Cell.print p n) s b x) :
    K.Bd (-w) ((duct (s.loom.beam b).port n).labels x - spotY s b) := by
  apply Scale.Bd.congr h
  evt [tube (p := p) (mem hs b) n] with e
  rw [e]

lemma law (hs : Spot.Ready t s) (n : ℋ ℤ) : DabLaw s (Cell.print s.loom.sender n) := by
  have h := hs.center_bd
  have hw : K.Bd (-0.8 * l) s.center := h.mono (by pay)
  constructor
  · intro b
    exact (edge (mem hs b) hw).size
  · exact view (mem hs false) (sender s _) n hw
  · exact close _ _ h
  · intro w _ x hx hg
    have d := (EdgeKit.intersection (mem hs false) (mem hs true)
      (sender s _) (sender s _) (Ev.all s.loom.beam_ne) h h (coarse hx)
      (by simp only [sub_self, X.tail_zero]; exact .zero) (hit hs (hg false)) (hit hs (hg true))).2
    refine ⟨?_, d⟩
    apply (from_lip s.loom.sender n d).congr
    evt [Photo.data] with photo
    rw [photo.from_to]
    rfl
  · intro b
    apply (EdgeKit.transverse (mem hs b) (mem hs (!b)) (sender s _) (sender s _)
      h (hs.dir b).bd (hs.dir b).transverse n).congr
    evt [tube (p := s.loom.sender) (mem hs b) n,
      tube (p := s.loom.sender) (mem hs (!b)) n] with e e'
    rw [e, e']
    rfl

lemma apart (hs : Spot.Ready t s) (hs' : Spot.Ready t' s')
    (he : Ev (s.loom.sender = s'.loom.sender)) (ha : Spot.Apart s s') (n : ℋ ℤ) :
    DabApart s s' (Cell.print s.loom.sender n) := by
  have ht : K.Lo (-l) ((s.center - s'.center) 0) := by
    apply (((K.pow_mag (-l)).lo.mul (ha.time he)).mono (by price only)).congr
    evt [hs.time, hs'.time] with h h'
    rw [Pi.sub_apply, h.2, h'.2, mul_sub]
  have spatial : K.Bd (-1.2*l) (X.tail (s.center - s'.center)) := by
    simp only [X.tail_sub]
    exact hs.space.sub hs'.space
  have address (b b' : Bool) (h : Ev (s.loom.beam b = s'.loom.beam b')) :
      K.Lo (-l) (spotY s b 0 - spotY s' b' 0) := by
    apply (EdgeKit.address (mem hs b) hs.center_bd hs'.center_bd ht spatial).congr
    evt [h]
    unfold spotY
    rw [h]
  refine ⟨address, ?_⟩
  intro b b' x hx hf hg
  rcases Ev.or_iff.mp (Ev.all (Classical.em (s.loom.beam b = s'.loom.beam b'))) with eq | ne
  · have d : K.Bd (-(r/2)) (spotY s b - spotY s' b') := by
      apply (Scale.Bd.sub hg hf).congr
      evt [eq]
      rw [eq, sub_sub_sub_cancel_left]
    exact (not_le.mpr (by pay)) ((address b b' eq).le (d.coord 0))
  · have hsnd : Ev ((s'.loom.beam b').sender = s.loom.sender) := by
      evt [he]
      rw [Loom.sender_beam, he]
    have d := (EdgeKit.intersection (mem hs b) (mem hs' b') (sender s _) hsnd ne
      hs.center_bd hs'.center_bd (coarse hx) spatial
      ((hit hs hf).mono (by pay)) ((hit hs' hg).mono (by pay))).1
    exact (not_le.mpr (by pay)) (ht.le (d.coord 0))

end Dab

-- end internal

public theorem patchKit : Usually PatchKit := /-impl-/ by
  filter_upwards [Dab.ready] with e h
  exact Dab.patchKit

public theorem dabKit : Usually DabKit := /-impl-/ by
  filter_upwards [Dab.ready] with e h
  exact { law := Dab.law, apart := Dab.apart }

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
