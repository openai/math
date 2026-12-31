module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailHistory
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailDeck
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Watch.CalcWatchAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BasicReal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.CropBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Displacement -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Loft.LoftAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailRepairAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailSmoothAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondUniform

-- internal

/-!
# Runs on station decks

* Extending runs from wedge to lab.
* `upgrade`, `upgrade_full`: all-orders estimates for a linear history
  on the wedge resp. on the full station.
* `patchForce`: repairing forces given in aligned coordinates, for
  global lab use.

Continues `Second.Tail.Upgrade`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section
noncomputable section

open Wedge Tail Aug Set
open Tail.DeckProof -- internal

variable {c : Source.Config}

namespace Tail

variable {s : ℋ (Station c)} {D : ℋ Drum} {G : Gauge}
  {I : ℋ (Set ℝ)} {w : ℋ (ℝ → ℝ)} {u : ℋ (Feed ℝ)} {x : ℋ (Run c ℝ)}

/-- History on full station gives one on deck. -/
theorem History.restrict (hx : History G D s.orbit I w u x) :
    History G D (s.deckPlay D) I w u x := /-impl-/ by
  refine { hx with lin := ?_, g := ?_, snap := ?_ }
  · exact hx.lin.mono fun h => Play.Crop.lin subset_stage h
  · exact fun y hy => hx.g y (hy.mono fun hh => subset_lab I hh)
  · exact fun t ht => snap_deck (hx.snap t ht)

end Tail

namespace Station.Deck

variable [c.Ready] {s : Station c} {D : Drum} (h : s.Deck D)
include h

/-! ## Extending runs

Extended runs are still runs: apply congruence on the past interval.
-/

-- begin internal

private lemma loft (G : Gauge) : Loft.Good ⟨G, s, D, s.deckPlay D⟩ := ⟨h.nominal G, h.good⟩

private lemma repairable : Repairable (s.deckPlay D).domain :=
  Ev.const_iff.mp (h.loft ordinary).repair_domain.1

-- end internal

section
variable {I : Set ℝ} {u : Feed ℝ} {x : Run c ℝ}

theorem extend_same (I : Set ℝ) (x : Run c ℝ) :
    (s.deckPlay D).Same I (extendRun (s.deckPlay D) x) x := /-impl-/
  ⟨fun _ _ => rfl, (h.repairable.eqOn x.g).mono
    (image_mono fun _ hx => hx.1)⟩

theorem extend_lin (hi : Past I) (hx : (s.deckPlay D).Lin I u x) :
    (s.deckPlay D).Lin I u (extendRun (s.deckPlay D) x) := /-impl-/ by
  have hh := extend_same h I x
  refine hx.congr_open h.host hi.open_set hi.lower ⟨hh.slots.symm, hh.g.symm⟩
    ⟨hx.reg.slots, fun y hy => ?_⟩
  exact h.repairable.con hi (fun z hz => hx.reg.g z ((Play.Charts.lab _).mpr hz))
    y ((Play.Charts.lab _).mp hy).2

theorem extend_periodic (hg : Cyl.Periodic x.g (s.deckPlay D).L) :
    Cyl.Periodic (extendRun (s.deckPlay D) x).g (s.deckPlay D).L := /-impl-/ by
  have H := h.host
  refine h.repairable.periodic (fun y => ?_) hg
  simpa using H.solves.charts.domain_shift (x := y) H.stage 1

theorem extend_zero (y : X 4) (hg : ∀ z ∈ (s.deckPlay D).domain, z 0 ≤ y 0 → x.g z = 0) :
    (extendRun (s.deckPlay D) x).g y = 0 := /-impl-/ by
  exact (h.repairable.past y x.g 0 hg).trans (congrFun h.repairable.zero y)

end

/-! ## Upgrading a linear history -/

section
variable {G : Gauge} {I : ℋ (Set ℝ)} {w : ℋ (ℝ → ℝ)}
  {u : ℋ (Feed ℝ)} {x : ℋ (Run c ℝ)}

-- Keep deck and instance parameters for consistency/API stability.

set_option linter.unusedSectionVars false in
/-- History on full station gives one on deck. -/
theorem restrict_history (hx : History G D s.orbit I w u x) :
    History G D (s.deckPlay D) I w u x := /-impl-/
  hx.restrict

/-- History on a deck: upgrade with run extended. -/
theorem upgrade (hw : Envelope G s.v.κ I w) (hx : History G D (s.deckPlay D) I w u x)
    (hf : WSmooth G D I w (order c - 1) (u.force ∘ (s.deckPlay D).phi)) :
    LinClear G s.v D (s.deckPlay D) I w u (extendRun (s.deckPlay D) x) := /-impl-/
  (h.nominal G).upgrade h.good (h.clear G) hw hx hf

/-- History on full station: upgrade on the deck for actual fields.

Consider both the given drum and the thicker one, with force control
through both. On the thicker drum, `upgrade_open` gives the regularity
needed for `upgrade_reg` on the original. -/
theorem upgrade_full (hw : Envelope G s.v.κ I w)
    (hx : History G D s.orbit I w u x)
    (hf : ∀ E : Drum, (D = E ∨ Thicker D E) → s.Nest E →
      WSmooth G E I w (order c - 1) (u.force ∘ s.orbit.phi)) :
    LinClear G s.v D s.orbit I w u x := /-impl-/ by
  obtain ⟨E, he, hn⟩ := h.thicker
  have hist : History G E s.orbit I w u x :=
    { hx with fits := hx.fits.mono fun h' => he.fitsLow h' }
  have thick := (hn.nominal h.good (he.fitsLow h.fits) G).upgrade_open h.good hw
    hist.restrict (hf E (.inr he) hn)
  have hg (y : ℋ (X 4)) (hy : Ev (y 0 ∈ I ∧ y ∈ D.wedge ∩ D.punct)) :
      UCAt ⊤ x.g (s.orbit.phi y) :=
    thick y (hy.mono fun t => ⟨t.1, he.strict t.2⟩)
  have hc := (h.nominal G).upgrade_reg h.good (h.clear G) hw hx.restrict
    (hf D (.inl rfl) h.nest) hg
  exact ⟨hc.slots, hc.smooth, hc.tail, hc.cusp, hc.lab⟩

end
end Station.Deck

/-! ## Repairing forces -/

/-- From a force specified in aligned coordinates (lab components). -/
@[expose] def Station.patchForce (s : Station c) (D : Drum) (A : ER.TenF) : ER.TenF :=
  repair D A ∘ s.orbit.psi

namespace Station.Deck

variable [c.Ready] {s : Station c} {D : Drum} (h : s.Deck D)

include h

-- begin internal

private lemma order_bound : (forceReg c : ℝ) + 1 ≤ order c - 1 := by
  unfold forceReg order
  push_cast
  linarith only [h.good.source.deep_α]

-- end internal

section

-- Keep the instance parameter here too for consistency/API stability.

set_option linter.unusedSectionVars false

theorem patch_aligned (A : ER.TenF) :
    s.patchForce D A ∘ s.orbit.phi = repair D A := /-impl-/ by
  funext x
  exact congrArg (repair D A) (h.good.solves.charts.psi_phi x)

theorem patch_eq (A : ER.TenF) :
    EqOn (s.patchForce D A ∘ s.orbit.phi) A (D.wedge ∩ D.punct) := /-impl-/ by
  rw [h.patch_aligned]
  obtain ⟨_, hd⟩ := h.nest.sturdy
  exact repair_eqOn hd A

theorem patch_periodic {A : ER.TenF}
    (ha : ∀ y ∈ D.wedge ∩ D.punct, A (y + X.cons s.L 0) = A y) :
    Cyl.Periodic (s.patchForce D A) s.L := /-impl-/ by
  obtain ⟨_, hd⟩ := h.nest.sturdy
  intro x
  change repair D A (s.orbit.psi (x + X.cons s.orbit.L 0)) = _
  rw [h.good.solves.charts.psi_shift_one]
  exact repair_periodic hd h.nest.echo ha _

theorem patch_zero {A : ER.TenF} (x : X 4)
    (ha : ∀ y ∈ D.wedge ∩ D.punct, y 0 ≤ x 0 → A y = 0) :
    s.patchForce D A x = 0 := /-impl-/ by
  obtain ⟨_, hd⟩ := h.nest.sturdy
  have eq := repair_past hd (s.orbit.psi x) A 0 (fun y hy ht =>
    ha y hy (by simpa only [Play.psi_time] using ht))
  rw [repair_zero hd] at eq
  exact eq

end

variable {G : Gauge} {I : ℋ (Set ℝ)} {w : ℋ (ℝ → ℝ)} {r : ℝ}
  {A : ℋ ER.TenF}

-- begin internal

private lemma drift (y : ℋ (X 4)) : G.Drift ⊤ s.orbit.psi y 1 1 :=
  (Source.chart_drift (x := y) ((clear h G).slots _).fst.fst
    ((h.loft G).pose _).liftFromOrdinary).2

-- end internal

/-- All-orders bound through the wedge. -/
theorem patch_smooth (hi : Ev (Past I)) (hw : Envelope G r I w)
    (ha : WSmooth G D I w (order c - 1) A) :
    WSmooth G D I w (order c - 1) (s.patchForce D A ∘ s.orbit.phi) := /-impl-/ by
  obtain ⟨_, hd⟩ := h.nest.sturdy
  simp only [h.patch_aligned]
  exact ha.repair (.const G hd) hi hw
    (lt_of_lt_of_le (by positivity) (order_bound h))

/-- Global high (finite) order bound for the patched lab field. -/
theorem patch_cb (ha : WSmooth G D univ 1 (order c - 1) A) :
    ∃ M : ℋ ℝ, G.Dom M 1 ∧ Ev (CBd (forceReg c) (s.patchForce D A) M) := /-impl-/ by
  obtain ⟨_, hd⟩ := h.nest.sturdy
  refine Gauge.cb_of_sym (r := 1) fun x => ?_
  exact (ha.sym_repair (.const G hd) (Ev.all .univ) (.one _ le_rfl _) (order_bound h)
    (s.orbit.psi x) (Ev.all trivial)).comp ((drift h x).lower le_top).fits_one

end Station.Deck

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
