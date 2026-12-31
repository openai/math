module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sill.ThirdTuneMiter
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitSeatAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitBackdrop
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthLayoutBoard
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLayoutValid
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTapeJets
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

/-!
# Preparations for tuning

Internal estimates at preliminary seats; common labels and weak chirps.
Gates before tuning.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tune.Serial

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Accelerate
open Ep

/-! ### Port data -/

open scoped Tactic.Generic

open Sill

section
open scoped Dominance

variable [Epoch] [Ladder] [Designed] {p : ℋ Port}

lemma chirp (hp : Ev (board.HasPort p)) {y : ℋ (X 3)} (hy : ordinary.Dom y 1) :
    ordinary.Sym ⊤ (fun v => K.val⁻¹ * (optic.chirp p).eval (H.val • v))
      y 1 (K.val ^ (-1 + 2 * χ)) := by
  have h := port_chirp p hp
  have ha : ordinary.Dom (optic.chirp p).a (K.val ^ (1.1 * χ)) := by dominance only [h.a]
  have hb : ordinary.Dom (optic.chirp p).b (K.val ^ (1.1 * χ)) := by dominance only [h.b]
  have v : ordinary.Sym ⊤ (fun v : X 3 => H.val • v) y 1 H.val :=
    ((Gauge.Sym.const (Gauge.Dom.refl (a := H.val))).smul (Gauge.Drift.id.sym hy)).mono
      (by dominance only)
  have q : ordinary.Sym ⊤ (fun v => (optic.chirp p).eval (H.val • v))
      y 1 (K.val ^ (2 * χ)) := by
    refine .add (.add (.const (by dominance only [h.c])) ?_)
      (((Gauge.Sym.const ha).bil v v).mono (by dominance only))
    let u : ordinary.Sym ⊤ (fun _ : X 3 => Mat.one 3) y 1 1 := .const (by dominance only)
    simpa only [Mat.one_bil] using
      (u.bil (.const hb) v).mono (t := K.val ^ (2 * χ)) (by dominance only)
  exact ((Gauge.Sym.const (Gauge.Dom.refl (a := K.val⁻¹))).mul q).mono (by dominance only)

lemma weak (hp : Ev (board.HasPort p)) : Weak (optic.chirp p) :=
  fun _ hy => (chirp hp hy).mono (by dominance only)

lemma ready [Seated] (hp : Ev (board.HasPort p)) {s : ℋ Sill} {g : ℋ (X 4 → Mat 4)}
    (hs : Solid s g) : Ready s g (optic.label p) (optic.chirp p) := by
  obtain ⟨C, hC, h⟩ := Seated.specs
  exact ⟨hs, ⟨C, hC, (h.and hp).mono fun h => h.1.label h.2⟩, weak hp⟩

omit [Ladder] [Designed] in
lemma gate (hp : Ev (board.HasPort p)) : Ev (p.gate ∈ board.gates) :=
  hp.mono fun h => h.elim And.left And.left

end

/-! ### Site -/

/-- Collection of inputs we already have for preliminary gates. -/
class Stage [Epoch] : Prop extends Seated, Backdrop, Designed, Ladder where
  gate_cv {x : ℋ (X 4)} : Cv x site → CvJet ⊤ stationI x flatI site

theorem stage : Usually Stage := by
  generic[5] ep =>
    have h_seated := demand% seated
    have h_backdrop := demand% backdrop
    have h_designed := demand% designed
    have h_ladder := demand% ladder
    exact ⟨(demand% station_gate_cv) _⟩

variable [Epoch] [Stage] {a : ℋ Addr}

lemma temporal : Ev (∀ y, TemporalAt 1 stationI y) := by
  evt [Backdrop.metric.regular] with h
  obtain ⟨_, h⟩ := h
  exact fun y => (h y).1.of_le (by decide)

lemma site_temp : Temporal (flatI site) :=
  (Backdrop.metric.limit.choose_spec site).1.temporal

lemma good (ha : Ev (a ∈ board.gates)) :
    GoodData stationI (seat a).x (seat a).A := by
  obtain ⟨_, _, hs⟩ := Seated.specs
  obtain ⟨_, hc, fr⟩ := Seated.coframe_cv ha
  have hx := Seated.center_cv ha
  exact ⟨temporal.mono fun h => h _,
    (hs.and ha).mono fun h => h.1.coframe h.2,
    ⟨_, _, _, fr, (Stage.gate_cv hx).tape_lim_of_le le_top, hc⟩⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tune.Serial
