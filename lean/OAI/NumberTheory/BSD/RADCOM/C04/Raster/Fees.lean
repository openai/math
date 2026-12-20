module
public import OAI.NumberTheory.BSD.RADCOM.C04.Raster.Diagram
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Costs
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.BoxBasic
import OAI.NumberTheory.BSD.RADCOM.C04.First.Pull

/-!
# Cost readout

The costs on the initial ultralimit over a live stem equal costs in
the residual frame, because the projection's kernel has zero cost and
cost descends. Thus the frame's estimates transfer directly.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Raster

open Filter OAI.NumberTheory.HeckeWeil.AR Jet FA First

namespace Hatch
variable {s : Study} {x : TI} (h : Hatch s x) {t : Tariff s.E}
variable {k : ℕ} {B : Box} {P : s.Pt} {a : ℝ}

private abbrev room := h.Y.arena (s.p.ρ x)

variable [ProjectionAPI]

private lemma len_sub (y z) :
    len (h.p.comap y) - len (h.p.comap z) = len y - len z := by
  rw [h.epi.len_comap, h.epi.len_comap, add_sub_add_left_eq_sub]

private lemma r_comap [GeometryAPI] (y) :
    (s.arena x).r (h.p.comap y) = h.room.r y := by
  change len _ - len (s.stem x) = _
  rw [← h.ker]
  exact h.len_sub y ⊥

variable [AngleAPI.{1,0}]

private lemma cost (y) :
    (s.arena x).cost (h.p.comap y) = h.room.cost y :=
  h.cost_comap y

private lemma atMost {y u} (hy : h.room.AtMost y u) :
    (s.arena x).AtMost (h.p.comap y) u := by
  rw [Arena.AtMost, h.cost]
  exact hy

private lemma flaw (y z) :
    (s.arena x).flaw (h.p.comap y) (h.p.comap z) = h.room.flaw y z := by
  rw [Arena.flaw, ← h.epi.comap_sup, h.cost, h.cost, h.cost]
  rfl

variable [GeometryAPI]

private lemma unary {u y} (hy : UnaryCharge t h.room a k B P u y) :
    UnaryCharge t (s.arena x) a k B P (h.p.comap u) (h.p.comap y) := by
  rw [UnaryCharge, h.flaw, ← Pull.comap_inf, h.r_comap]
  exact hy

private lemma gridCharge {u y} (hy : GridCharge t h.room a k B u y) :
    GridCharge t (s.arena x) a k B (h.p.comap u) (fun i => h.p.comap (y i)) where
  cover := by
    rw [← h.epi.comap_iSup]
    exact h.p.comap_mono hy.cover
  indep := by
    simp only [← h.epi.comap_iSup, ← h.epi.comap_sup, h.len_sub]
    exact hy.indep
  bill := by
    simp only [h.flaw, ← Pull.comap_inf, h.cost, h.r_comap]
    exact hy.bill

namespace Focus
variable {h} {v : QRow ℕ} {j : s.Ax} (hf : h.Focus j v) {C : ℝ}
include hf

omit [ProjectionAPI] [GeometryAPI] [AngleAPI.{1,0}] in
private lemma setup (hc : ∀ n, (s.T n).Price C) :
    Setup s.U h.page j C (s.p.ρ x) (s.p.span x v) where
  valid := .of_forall fun _ => inferInstance
  price := .of_forall fun _ => hc _
  sub := s.field_const
  unram _ hp := .of_forall fun _ => by rw [Study.tape, s.field]; exact hp.2 _
  page := .of_forall h.valid
  span := .of_forall hf.span_page
  rho := .of_forall h.rho

lemma costs (ht : Covers C t) (hc : ∀ n, (s.T n).Price C) :
    UnaryCosts t (s.arena x) (s.p.span x v) (s.D.root x) (s.D.shoot x v) := by
  have H := ht.costs h.Y (hf.setup hc)
  have b {k} {B : Box} (hw : B.mass ≤ s.p.w x) (c : FA.Color s.E k) :
      (s.D.root x).bareC k c B = h.p.comap ((root h.page h.Y).bareC k c B) :=
    h.bareC hw c
  have d {k} {B : Box} {P β} (hw : B.mass ≤ s.p.w x)
      (hp : P ∈ fieldLabels s.E k) (hb : 0 < β) (c : FA.Color s.E k) :
      (s.D.shoot x v).coneC k c P β B =
        h.p.comap ((Jet.shoot h.page h.Y j).coneC k c P β B) :=
    hf.shootC hw hp hb c
  constructor
  · intro k c B hw
    rw [b hw, h.r_comap]
    exact h.atMost (H.bare k c hw)
  · intro k c B P β hw hp hb
    rw [d hw hp hb]
    exact h.atMost (H.cone k c hw hp hb)
  · intro k c B P r β hB hp hr hr' hb hw hT
    rw [b ((Box.mass_le_mass (le_roof B hb hr.le)).trans hw), d hw hp hb]
    exact h.unary (H.unary k c hB hp hr hr' hb hw hT)
  · intro k c B β hk hB hb hw hT
    have hpitch := pitch_pos k (h.live.span_pos hf.probe)
    rw [b ((Box.mass_le_mass (le_roof B hb hpitch.le)).trans hw)]
    rw [funext (fun P : grid s.E k => d hw (s.E.grid_le_packetField k P.prop) hb c)]
    exact h.gridCharge (H.grid k c hk hB hb hw hT)

end Focus
end Hatch

end OAI.NumberTheory.BSD.RADCOM.C04.Raster
