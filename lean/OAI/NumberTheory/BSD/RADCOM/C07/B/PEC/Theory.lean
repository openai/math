module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.PEC.Render
public import OAI.NumberTheory.BSD.RADCOM.C07.B.PEC.Events
import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.Spec
import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Spec.Basic

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.VMark.Paint
open Sheet Pen HMat Cones

-- Throughout a fixed setup.
set_option linter.unusedSectionVars false

variable [JointTheory] [Coh.MarkerAPI] [LoomTheory]
  [Coh.HJetAPI] [Coh.HWallsAPI] [Tower.BaseMultAPI] [LitMult.Arithmetic]
  [Pen.Laws] [PairedThm.{0,1}]

namespace Setup
variable {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
  {W : Coh} [W.Coords] [W.TorComplete] {P : GoodSet} [W.RRegular P]
  {h : Color} {v : VMark T h W P} {z : Finset ℕ} {c K : ℝ}
variable {m : Pairing (h.curve T.E).dyadic} {p : Nat.Primes} {d w : ℝ}
  {B : Box} {A C D : HMat ℕ}
variable {r : Rect (h.curve T.E).dyadic} {e : Event}

local notation "S" => (v.y ∪ z)

variable (h₀ : Setup v v.y z c K m)
include h₀

private theorem event_at (he : e.Valid B m.s) (hD : D.DP S) :
    v.eventKer z B w m e D = (grid v v.y z w B D).event B m e :=
  ((h₀.plot w).event he).dp hD

private theorem event_dp (he : e.Valid B m.s) (ha : A.DP v.y) (hc : C.DP z) (w) :
    v.eventKer z B w m e (A+C) = ((v.loom A C).net B w).event B m e := by
  rw [h₀.event_at he (ha.add_union hc), h₀.grid_add ha hc]

private theorem events : v.EventCuts v.y z c m where
  pec he w := ((h₀.plot w).event he).pec (h₀.pd _ w) (v.slot_bun ..)
  lattice B w := (h₀.plot w).lattice B
  dp := h₀.event_dp
  rank {B e D} he hD w := by
    change (((F v z w B).obj D).quot (v.eventKer z B w m e D)).rk = _
    rw [h₀.event_at he hD, Ob.rk_quot (((h₀.plot w).event he).le hD)]
    exact (h₀.plot w).rank hD he
  spec_dp he ha hc hp hd w := by
    rw [spec, h₀.event_dp he ha hc, h₀.obj ha hc]
    exact (h₀.loom ha hc).spec_event (h₀.bundle_loom ha hc _ w) hp hd he
  box hb hD w := (h₀.plot w).box_eq hD hb
  comap he hb he' hD w := (h₀.plot w).comap hD he hb he'
  map_dp he hb he' hD w := (h₀.plot w).map hD he hb he'

private theorem rect_dp (hr : r.Valid B (v.y.disjSum z))
    (ha : A.DP v.y) (hc : C.DP z) (w) :
    v.rectKer z B w r (A+C) = ((v.loom A C).net B w).anyRect r := by
  rw [← h₀.grid_add ha hc]
  exact ((h₀.plot w).rect hr).dp (ha.add_union hc)

private theorem rematch {m' : Pairing (h.curve T.E).dyadic}
    (hv : m'.Valid v.y z) (hs : m'.Signed) : Setup v v.y z c K m' :=
  ⟨h₀.valid,h₀.good,h₀.room,hv,hs⟩

private theorem generic : v.PECLaw v.y z c where
  rf_dp := h₀.rf
  obj_dp := h₀.obj
  mult := h₀.mult
  loom ha hc hv hs := (h₀.rematch hv hs).loom ha hc
  gres_hom _ w := h₀.γ_hom _ _ w
  gres_epi hb _ := h₀.γ_epi hb
  rect hr w := ((h₀.plot w).rect hr).pec (h₀.pd _ w) (v.slot_bun ..)
  rect_dp := h₀.rect_dp
  rect_spec_dp hr ha hc hp hd w := by
    rw [spec, h₀.rect_dp hr ha hc, h₀.obj ha hc]
    exact (h₀.loom ha hc).spec_anyRect (h₀.bundle_loom ha hc _ w) hp hd hr
  events hv hs := (h₀.rematch hv hs).events

variable (hp : p ∈ P) (hd : 0 ≤ d)
include hp hd

private theorem rect_extending (hr : r.Valid B (v.y.disjSum z)) :
    Extending S (G v z p d w B)
      (fun D => (area v v.y z p d w B D).anyRect r)
      ((v.slot z B w).spec (W.place p) d (v.rectKer z B w r)) := by
  refine spec_extending (h₀.generic.rect hr w).lex.toStable (v.slot_bun ..)
    (W.extended p) hd ?_
  intro D hD
  obtain ⟨A,C,ha,hc,rfl⟩ := hD.split h₀.dis
  rw [h₀.area_add ha hc]
  exact h₀.generic.rect_spec_dp hr ha hc hp hd w

private theorem event_extending (he : e.Valid B m.s) :
    Extending S (G v z p d w B)
      (fun D => (area v v.y z p d w B D).event B m e)
      ((v.slot z B w).spec (W.place p) d (v.eventKer z B w m e)) := by
  refine spec_extending (h₀.events.pec he w).lex.toStable (v.slot_bun ..)
    (W.extended p) hd ?_
  intro D hD
  obtain ⟨A,C,ha,hc,rfl⟩ := hD.split h₀.dis
  rw [h₀.area_add ha hc]
  exact h₀.events.spec_dp he ha hc hp hd w

private theorem loc_lattice (hs : v.Spec v.y) :
    TailLattice S B m (G v z p d w B).full
      (fun e => (v.slot z B w).spec (W.place p) d (v.eventKer z B w m e)) := by
  refine (h₀.loc_plot hs hp hd w).lattice_of_extending (fun _ he => h₀.event_extending hp hd he) ?_
  intro e f D he hf hi hD
  have dom {r : Event} (hr : r.Valid B m.s) :
      (W.place p).Dom ((v.slot z B w).obj D) (v.eventKer z B w m r D) :=
    (W.extended p).dom ⟨h₀.bun B w D, (h₀.events.pec hr w).lex.le ((h₀.pd B w).mem hD)⟩
  exact (dom hf).mono hd (dom he) ((h₀.events.lattice B w).anti he hf hi hD)

private theorem spec_law (hs : v.Spec v.y) : v.SpecPECLaw v.y z p d where
  rect hr w := ((h₀.loc_plot hs hp hd w).rect hr).spec_pec (h₀.rect_extending hp hd hr)
  event hv hi he w :=
    let s := h₀.rematch hv hi
    ((s.loc_plot hs hp hd w).event he).spec_pec (s.event_extending hp hd he)
  lattice hv hi _ _ := (h₀.rematch hv hi).loc_lattice hp hd hs

omit h₀ hp hd in
private theorem initial {y} (hv : v.Valid y c K) (good : ∀ p ∈ P, T.E.Good p)
    (room : Room h y z) : ∃ m, Setup v y z c K m := by
  refine ⟨⟨∅, _root_.id, fun _ => _root_.id⟩, hv, good, room, ?_, ?_⟩
  · constructor <;> simp
  · simp [Pairing.Signed]

end Setup

public theorem theory : PECTheory where
  generic hv good room := by
    obtain rfl := hv.y_eq
    obtain ⟨_,s⟩ := Setup.initial hv good room
    exact s.generic
  spec hv good room _ _ hp hd := by
    obtain rfl := hv.y_eq
    obtain ⟨_,s⟩ := Setup.initial hv.toValid good room
    exact s.spec_law hp hd hv.toSpec

end OAI.NumberTheory.BSD.RADCOM.VMark.Paint
